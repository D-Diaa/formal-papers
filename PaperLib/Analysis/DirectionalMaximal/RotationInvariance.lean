module

public import PaperLib.Analysis.DirectionalMaximal.NormedLpBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Rotation Invariance and Quadrant Reduction for Directional Maximal Operators

This module establishes planar rotation invariance of directional and line maximal operators,
finite-union stability and rotation invariance of `AdmitsKakeyaTypeSets`, and the four-sector
decomposition reducing an arbitrary planar slope set `Ω ⊆ ℝ` to four subsets of `[0, 1]`.

## Main declarations

* `MeasureTheory.rotPlanar`: counterclockwise rotation of `EuclideanSpace ℝ (Fin 2)` by angle `φ`
  as a linear isometry equivalence.
* `MeasureTheory.PlanarRect.rotate`: rotation of a `PlanarRect` by angle `φ`.
* `MeasureTheory.lineMaximalAngleLpNormOn_translate`,
  `MeasureTheory.isLineMaximalAngleBoundedOn_translate`,
  `MeasureTheory.directionalMaximalAngleLpNormOn_translate`,
  `MeasureTheory.isDirectionalMaximalAngleBoundedOn_translate`: invariance of directional and line
  maximal $L^p(\mathbb{R}^2; F)$ operator norms and boundedness under angular shifts.
* `MeasureTheory.AdmitsKakeyaTypeSets.mono`, `MeasureTheory.admitsKakeyaTypeSets_union`,
  `MeasureTheory.admitsKakeyaTypeSets_translate_angles`: monotonicity, finite-union stability, and
  angular-shift invariance of `AdmitsKakeyaTypeSets`.
* `MeasureTheory.quadrantAngleSector`, `MeasureTheory.quadrantNormalizedSlopes`,
  `MeasureTheory.quadrantNormalizedSlopes_subset_Icc`,
  `MeasureTheory.isLineMaximalBoundedOn_iff_forall_quadrant`,
  `MeasureTheory.isCenteredDirectionalMaximalBoundedOn_iff_forall_quadrant`,
  `MeasureTheory.admitsKakeyaTypeSets_iff_exists_quadrant`: four-quadrant normalization reducing
  arbitrary slope sets `Ω ⊆ ℝ` to subsets of `[0, 1]`.
-/

public section

namespace MeasureTheory

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

/-! ### Planar rotation isometry -/

/-- Counterclockwise planar rotation by angle `φ : ℝ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotPlanar (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let toLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ x 0 • PlanarRect.dirVec φ + x 1 • PlanarRect.perpVec φ
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let invLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦
        WithLp.toLp 2 ![inner ℝ y (PlanarRect.dirVec φ), inner ℝ y (PlanarRect.perpVec φ)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [inner_smul_left] }
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap toLin invLin
        (by
          ext y i
          have hsq := Real.cos_sq_add_sin_sq φ
          fin_cases i
          · change inner ℝ y (PlanarRect.dirVec φ) * PlanarRect.dirVec φ 0 +
                inner ℝ y (PlanarRect.perpVec φ) * PlanarRect.perpVec φ 0 = y 0
            rw [PlanarRect.inner_dirVec_eq, PlanarRect.inner_perpVec_eq,
              PlanarRect.dirVec_apply_zero, PlanarRect.perpVec_apply_zero]
            calc (y 0 * Real.cos φ + y 1 * Real.sin φ) * Real.cos φ +
                    (-y 0 * Real.sin φ + y 1 * Real.cos φ) * -Real.sin φ
                = y 0 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = y 0 := by rw [hsq, mul_one]
          · change inner ℝ y (PlanarRect.dirVec φ) * PlanarRect.dirVec φ 1 +
                inner ℝ y (PlanarRect.perpVec φ) * PlanarRect.perpVec φ 1 = y 1
            rw [PlanarRect.inner_dirVec_eq, PlanarRect.inner_perpVec_eq,
              PlanarRect.dirVec_apply_one, PlanarRect.perpVec_apply_one]
            calc (y 0 * Real.cos φ + y 1 * Real.sin φ) * Real.sin φ +
                    (-y 0 * Real.sin φ + y 1 * Real.cos φ) * Real.cos φ
                = y 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = y 1 := by rw [hsq, mul_one])
        (by
          ext x i
          fin_cases i <;> simp [toLin, invLin, inner_add_left, inner_smul_left])
    norm_map' := fun x ↦ by
      change ‖toLin x‖ = ‖x‖
      have hsq : ‖toLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PlanarRect.dirVec_apply_zero, PlanarRect.dirVec_apply_one,
          PlanarRect.perpVec_apply_zero, PlanarRect.perpVec_apply_one, Real.norm_eq_abs, sq_abs]
        have h := Real.cos_sq_add_sin_sq φ
        calc (x 0 * Real.cos φ + x 1 * -Real.sin φ) ^ 2 +
                (x 0 * Real.sin φ + x 1 * Real.cos φ) ^ 2
            = (x 0 ^ 2 + x 1 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = x 0 ^ 2 + x 1 ^ 2 := by rw [h, mul_one]
      nlinarith [norm_nonneg (toLin x), norm_nonneg x] }

lemma rotPlanar_def (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotPlanar φ x = x 0 • PlanarRect.dirVec φ + x 1 • PlanarRect.perpVec φ := by rfl

@[simp]
lemma rotPlanar_apply_zero (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotPlanar φ x 0 = x 0 * Real.cos φ - x 1 * Real.sin φ := by
  simp [rotPlanar_def, sub_eq_add_neg]

@[simp]
lemma rotPlanar_apply_one (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotPlanar φ x 1 = x 0 * Real.sin φ + x 1 * Real.cos φ := by
  simp [rotPlanar_def]

@[simp]
lemma rotPlanar_dirVec (φ θ : ℝ) :
    rotPlanar φ (PlanarRect.dirVec θ) = PlanarRect.dirVec (θ + φ) := by
  ext i
  fin_cases i
  · simp [Real.cos_add]
  · simp [Real.sin_add]; ring

@[simp]
lemma rotPlanar_perpVec (φ θ : ℝ) :
    rotPlanar φ (PlanarRect.perpVec θ) = PlanarRect.perpVec (θ + φ) := by
  ext i
  fin_cases i
  · simp [Real.sin_add]; ring
  · simp [Real.cos_add]; ring

@[simp]
lemma rotPlanar_symm (φ : ℝ) : (rotPlanar φ).symm = rotPlanar (-φ) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  apply (rotPlanar φ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · change x 0 = rotPlanar φ (rotPlanar (-φ) x) 0
    rw [rotPlanar_apply_zero, rotPlanar_apply_zero, rotPlanar_apply_one,
      Real.cos_neg, Real.sin_neg]
    linear_combination (x 0) * (Real.cos_sq_add_sin_sq φ).symm
  · change x 1 = rotPlanar φ (rotPlanar (-φ) x) 1
    rw [rotPlanar_apply_one, rotPlanar_apply_zero, rotPlanar_apply_one,
      Real.cos_neg, Real.sin_neg]
    linear_combination (x 1) * (Real.cos_sq_add_sin_sq φ).symm

lemma rotPlanar_measurePreserving (φ : ℝ) :
    MeasurePreserving (rotPlanar φ) volume volume :=
  (rotPlanar φ).measurePreserving

lemma rotPlanar_volume_image (φ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (rotPlanar φ '' S) = volume S := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (rotPlanar φ).toHomeomorph.toMeasurableEquiv
  have he_symm : MeasurePreserving e.symm volume volume :=
    (rotPlanar φ).symm.measurePreserving
  have himg : rotPlanar φ '' S = e.symm ⁻¹' S :=
    Equiv.image_eq_preimage_symm (rotPlanar φ).toEquiv S
  rw [himg, ← e.symm.map_apply S, he_symm.map_eq]

/-! ### Rotating planar rectangles -/

namespace PlanarRect

/-- Rotate a planar rectangle `R` counterclockwise by angle `φ`, provided `R.angle + φ ∈ [0, π)`. -/
noncomputable def rotate (R : PlanarRect) (φ : ℝ)
    (h0 : 0 ≤ R.angle + φ) (hpi : R.angle + φ < Real.pi) :
    PlanarRect where
  center := rotPlanar φ R.center
  angle := R.angle + φ
  halfLength := R.halfLength
  halfWidth := R.halfWidth
  angle_nonneg := h0
  angle_lt_pi := hpi
  halfWidth_pos := R.halfWidth_pos
  halfWidth_le_halfLength := R.halfWidth_le_halfLength

lemma rotate_def (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ) (hpi : R.angle + φ < Real.pi) :
    R.rotate φ h0 hpi =
      ⟨rotPlanar φ R.center, R.angle + φ, R.halfLength, R.halfWidth,
        h0, hpi, R.halfWidth_pos, R.halfWidth_le_halfLength⟩ := by rfl

@[simp]
lemma rotate_center (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ) (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).center = rotPlanar φ R.center := by rfl

@[simp]
lemma rotate_angle (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ) (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).angle = R.angle + φ := by rfl

@[simp]
lemma rotate_halfLength (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ)
    (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).halfLength = R.halfLength := by rfl

@[simp]
lemma rotate_halfWidth (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ)
    (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).halfWidth = R.halfWidth := by rfl

lemma rotate_length (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ)
    (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).length = R.length := by
  simp [length_eq]

lemma rotate_width (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ)
    (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).width = R.width := by
  simp [width_eq]

lemma rotate_toSet (R : PlanarRect) (φ : ℝ) (h0 : 0 ≤ R.angle + φ)
    (hpi : R.angle + φ < Real.pi) :
    (R.rotate φ h0 hpi).toSet = rotPlanar φ '' R.toSet := by
  ext y
  rw [mem_toSet_iff, rotate_center, rotate_angle, rotate_halfLength, rotate_halfWidth,
    ← rotPlanar_dirVec φ R.angle, ← rotPlanar_perpVec φ R.angle]
  have hy_eq : y - rotPlanar φ R.center = rotPlanar φ ((rotPlanar φ).symm y - R.center) := by
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
  rw [hy_eq, (rotPlanar φ).inner_map_map, (rotPlanar φ).inner_map_map]
  constructor
  · intro hmem
    exact ⟨(rotPlanar φ).symm y, (mem_toSet_iff R _).mpr hmem,
      LinearIsometryEquiv.apply_symm_apply _ y⟩
  · rintro ⟨x, hx, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (mem_toSet_iff R x).mp hx

lemma rotate_reach_toSet (A : ℝ) (hA : 1 ≤ A) (R : PlanarRect) (φ : ℝ)
    (h0 : 0 ≤ R.angle + φ) (hpi : R.angle + φ < Real.pi) :
    ((R.rotate φ h0 hpi).reach A hA).toSet = rotPlanar φ '' (R.reach A hA).toSet := by
  have h0' : 0 ≤ (R.reach A hA).angle + φ := by simpa using h0
  have hpi' : (R.reach A hA).angle + φ < Real.pi := by simpa using hpi
  have hrect : (R.rotate φ h0 hpi).reach A hA = (R.reach A hA).rotate φ h0' hpi' := by
    ext <;> simp [reach_def, rotate_def]
  rw [hrect, rotate_toSet]

end PlanarRect

/-! ### Invariance of directional maximal operators and $L^p$ norms under angular shifts -/

section AngleInvariance

private lemma eLpNorm_comp_rotPlanar {F : Type*} [NormedAddCommGroup F]
    (g : EuclideanSpace ℝ (Fin 2) → F) (p : ℝ≥0∞) (φ : ℝ) :
    eLpNorm (g ∘ rotPlanar φ) p volume = eLpNorm g p volume := by
  by_cases hg : AEStronglyMeasurable g volume
  · exact eLpNorm_comp_measurePreserving hg (rotPlanar_measurePreserving φ)
  · have hnot : ¬ AEStronglyMeasurable (g ∘ rotPlanar φ) volume := by
      intro hcomp
      have hback : AEStronglyMeasurable ((g ∘ rotPlanar φ) ∘ rotPlanar (-φ)) volume :=
        memLp_zero_iff_aestronglyMeasurable.mp
          ((memLp_zero_iff_aestronglyMeasurable.mpr hcomp).comp_measurePreserving
            (rotPlanar_measurePreserving (-φ)))
      have heq : (g ∘ rotPlanar φ) ∘ rotPlanar (-φ) = g := by
        ext x
        simp only [Function.comp_apply, ← rotPlanar_symm φ,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq] at hback
      exact hg hback
    simp [eLpNorm, hg, hnot]

private lemma eLpNorm_comp_rotPlanar_ennreal (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (p : ℝ≥0∞) (φ : ℝ) :
    eLpNorm (g ∘ rotPlanar φ) p volume = eLpNorm g p volume := by
  by_cases hg : AEStronglyMeasurable g volume
  · exact eLpNorm_comp_measurePreserving hg (rotPlanar_measurePreserving φ)
  · have hnot : ¬ AEStronglyMeasurable (g ∘ rotPlanar φ) volume := by
      intro hcomp
      have hback : AEStronglyMeasurable ((g ∘ rotPlanar φ) ∘ rotPlanar (-φ)) volume :=
        memLp_zero_iff_aestronglyMeasurable.mp
          ((memLp_zero_iff_aestronglyMeasurable.mpr hcomp).comp_measurePreserving
            (rotPlanar_measurePreserving (-φ)))
      have heq : (g ∘ rotPlanar φ) ∘ rotPlanar (-φ) = g := by
        ext x
        simp only [Function.comp_apply, ← rotPlanar_symm φ,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq] at hback
      exact hg hback
    simp [eLpNorm, hg, hnot]

private lemma memLp_comp_rotPlanar_iff {F : Type*} [NormedAddCommGroup F]
    (g : EuclideanSpace ℝ (Fin 2) → F) (p : ℝ≥0∞) (φ : ℝ) :
    MemLp (g ∘ rotPlanar φ) p volume ↔ MemLp g p volume := by
  constructor
  · intro hcomp
    have hback := hcomp.comp_measurePreserving (rotPlanar_measurePreserving (-φ))
    have heq : (g ∘ rotPlanar φ) ∘ rotPlanar (-φ) = g := by
      ext x
      simp only [Function.comp_apply, ← rotPlanar_symm φ,
        LinearIsometryEquiv.apply_symm_apply]
    rwa [heq] at hback
  · intro hg
    exact hg.comp_measurePreserving (rotPlanar_measurePreserving φ)

lemma lineMaximalAngleOp_translate {F : Type*} [NormedAddCommGroup F]
    (Θ : Set ℝ) (φ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp ((· + φ) '' Θ) f (rotPlanar φ x) =
      lineMaximalAngleOp Θ (f ∘ rotPlanar φ) x := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [lineMaximalAngleOp_def]
    refine iSup₂_le fun ψ ⟨θ, hθ, hψ⟩ ↦ iSup_le fun h ↦ iSup_le fun hh ↦ ?_
    subst hψ
    have hvec : ∀ s : ℝ, rotPlanar φ x + s • PlanarRect.dirVec (θ + φ) =
        rotPlanar φ (x + s • PlanarRect.dirVec θ) := fun s ↦ by
      rw [map_add, map_smul, rotPlanar_dirVec]
    simp_rw [hvec]
    exact avg_le_lineMaximalAngleOp (f := f ∘ rotPlanar φ) hθ hh x
  · conv_lhs => rw [lineMaximalAngleOp_def]
    refine iSup_le fun θ ↦ iSup_le fun hθ ↦ iSup_le fun h ↦ iSup_le fun hh ↦ ?_
    have hvec : ∀ s : ℝ, rotPlanar φ (x + s • PlanarRect.dirVec θ) =
        rotPlanar φ x + s • PlanarRect.dirVec (θ + φ) := fun s ↦ by
      rw [map_add, map_smul, rotPlanar_dirVec]
    simp_rw [Function.comp_apply, hvec]
    exact avg_le_lineMaximalAngleOp (f := f)
      (Set.mem_image_of_mem (· + φ) hθ) hh (rotPlanar φ x)

theorem lineMaximalAngleLpNormOn_translate (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (φ : ℝ) (p : ℝ≥0∞) :
    lineMaximalAngleLpNormOn F ((· + φ) '' Θ) p = lineMaximalAngleLpNormOn F Θ p := by
  rw [lineMaximalAngleLpNormOn_def, lineMaximalAngleLpNormOn_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
    let g : EuclideanSpace ℝ (Fin 2) → F := f ∘ rotPlanar φ
    have hg_mem : MemLp g p volume := (memLp_comp_rotPlanar_iff f p φ).mpr hf
    have hg_el : eLpNorm g p volume = eLpNorm f p volume := eLpNorm_comp_rotPlanar f p φ
    have hg_ne : eLpNorm g p volume ≠ 0 := by rwa [hg_el]
    have hop_eq : lineMaximalAngleOp Θ g =
        (lineMaximalAngleOp ((· + φ) '' Θ) f) ∘ rotPlanar φ :=
      funext fun x ↦ (lineMaximalAngleOp_translate Θ φ f x).symm
    have hop_el : eLpNorm (lineMaximalAngleOp ((· + φ) '' Θ) f) p volume =
        eLpNorm (lineMaximalAngleOp Θ g) p volume := by
      rw [hop_eq, eLpNorm_comp_rotPlanar_ennreal]
    rw [hop_el, ← hg_el]
    exact le_iSup_of_le g (le_iSup_of_le hg_mem (le_iSup_of_le hg_ne le_rfl))
  · refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hne ↦ ?_
    let f : EuclideanSpace ℝ (Fin 2) → F := g ∘ rotPlanar (-φ)
    have hf_comp : f ∘ rotPlanar φ = g := by
      ext x
      simp only [f, Function.comp_apply, ← rotPlanar_symm φ,
        LinearIsometryEquiv.symm_apply_apply]
    have hf_mem : MemLp f p volume := (memLp_comp_rotPlanar_iff g p (-φ)).mpr hg
    have hf_el : eLpNorm f p volume = eLpNorm g p volume := eLpNorm_comp_rotPlanar g p (-φ)
    have hf_ne : eLpNorm f p volume ≠ 0 := by rwa [hf_el]
    have hop_eq : lineMaximalAngleOp Θ g =
        (lineMaximalAngleOp ((· + φ) '' Θ) f) ∘ rotPlanar φ := by
      ext x
      rw [Function.comp_apply, lineMaximalAngleOp_translate, hf_comp]
    have hop_el : eLpNorm (lineMaximalAngleOp Θ g) p volume =
        eLpNorm (lineMaximalAngleOp ((· + φ) '' Θ) f) p volume := by
      rw [hop_eq, eLpNorm_comp_rotPlanar_ennreal]
    rw [hop_el, ← hf_el]
    exact le_iSup_of_le f (le_iSup_of_le hf_mem (le_iSup_of_le hf_ne le_rfl))

theorem isLineMaximalAngleBoundedOn_translate (F : Type*) [NormedAddCommGroup F]
    (Θ : Set ℝ) (φ : ℝ) (p : ℝ≥0∞) :
    IsLineMaximalAngleBoundedOn F ((· + φ) '' Θ) p ↔
      IsLineMaximalAngleBoundedOn F Θ p := by
  rw [isLineMaximalAngleBoundedOn_def, isLineMaximalAngleBoundedOn_def,
    lineMaximalAngleLpNormOn_translate]

lemma directionalMaximalAngleOpOn_translate {F : Type*} [NormedAddCommGroup F]
    {Θ : Set ℝ} {φ : ℝ}
    (hΘ : ∀ θ ∈ Θ, θ ∈ Set.Ico 0 Real.pi ∧ θ + φ ∈ Set.Ico 0 Real.pi)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn ((· + φ) '' Θ) f (rotPlanar φ x) =
      directionalMaximalAngleOpOn Θ (f ∘ rotPlanar φ) x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (rotPlanar φ).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := rotPlanar_measurePreserving φ
  have hint_rot : ∀ R : PlanarRect, ∀ h0 : 0 ≤ R.angle + φ, ∀ hpi : R.angle + φ < Real.pi,
      (volume (R.rotate φ h0 hpi).toSet)⁻¹ *
          ∫⁻ y in (R.rotate φ h0 hpi).toSet, ‖f y‖ₑ =
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖(f ∘ rotPlanar φ) y‖ₑ := by
    intro R h0 hpi
    rw [PlanarRect.rotate_toSet, rotPlanar_volume_image]
    congr 1
    exact (he.setLIntegral_comp_emb e.measurableEmbedding (fun y ↦ ‖f y‖ₑ) R.toSet).symm
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [directionalMaximalAngleOpOn_def]
    refine iSup_le fun R' ↦ iSup_le fun hR' ↦ iSup_le fun hxR' ↦ ?_
    rcases hR' with ⟨θ, hθ, hR'ang⟩
    let R : PlanarRect :=
      { center := rotPlanar (-φ) R'.center
        angle := θ
        halfLength := R'.halfLength
        halfWidth := R'.halfWidth
        angle_nonneg := (hΘ θ hθ).1.1
        angle_lt_pi := (hΘ θ hθ).1.2
        halfWidth_pos := R'.halfWidth_pos
        halfWidth_le_halfLength := R'.halfWidth_le_halfLength }
    have hrot_eq : R.rotate φ (hΘ θ hθ).2.1 (hΘ θ hθ).2.2 = R' := by
      ext <;> simp [R, PlanarRect.rotate_def, ← rotPlanar_symm, hR'ang]
    have hxR : x ∈ R.toSet := by
      rw [← hrot_eq, PlanarRect.rotate_toSet] at hxR'
      rcases hxR' with ⟨y, hy, hyx⟩
      rwa [(rotPlanar φ).injective hyx] at hy
    rw [← hrot_eq, hint_rot R (hΘ θ hθ).2.1 (hΘ θ hθ).2.2]
    exact avg_le_directionalMaximalAngleOpOn (R := R) hθ hxR
  · conv_lhs => rw [directionalMaximalAngleOpOn_def]
    refine iSup_le fun R ↦ iSup_le fun hR ↦ iSup_le fun hxR ↦ ?_
    let R' : PlanarRect := R.rotate φ (hΘ R.angle hR).2.1 (hΘ R.angle hR).2.2
    have hxR' : rotPlanar φ x ∈ R'.toSet := by
      rw [PlanarRect.rotate_toSet]
      exact ⟨x, hxR, rfl⟩
    rw [← hint_rot R (hΘ R.angle hR).2.1 (hΘ R.angle hR).2.2]
    exact avg_le_directionalMaximalAngleOpOn (R := R')
      (Set.mem_image_of_mem (· + φ) hR) hxR'

theorem directionalMaximalAngleLpNormOn_translate (F : Type*) [NormedAddCommGroup F]
    {Θ : Set ℝ} {φ : ℝ}
    (hΘ : ∀ θ ∈ Θ, θ ∈ Set.Ico 0 Real.pi ∧ θ + φ ∈ Set.Ico 0 Real.pi)
    (p : ℝ≥0∞) :
    directionalMaximalAngleLpNormOn F ((· + φ) '' Θ) p =
      directionalMaximalAngleLpNormOn F Θ p := by
  rw [directionalMaximalAngleLpNormOn_def, directionalMaximalAngleLpNormOn_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
    let g : EuclideanSpace ℝ (Fin 2) → F := f ∘ rotPlanar φ
    have hg_mem : MemLp g p volume := (memLp_comp_rotPlanar_iff f p φ).mpr hf
    have hg_el : eLpNorm g p volume = eLpNorm f p volume := eLpNorm_comp_rotPlanar f p φ
    have hg_ne : eLpNorm g p volume ≠ 0 := by rwa [hg_el]
    have hop_eq : directionalMaximalAngleOpOn Θ g =
        (directionalMaximalAngleOpOn ((· + φ) '' Θ) f) ∘ rotPlanar φ :=
      funext fun x ↦ (directionalMaximalAngleOpOn_translate hΘ f x).symm
    have hop_el : eLpNorm (directionalMaximalAngleOpOn ((· + φ) '' Θ) f) p volume =
        eLpNorm (directionalMaximalAngleOpOn Θ g) p volume := by
      rw [hop_eq, eLpNorm_comp_rotPlanar_ennreal]
    rw [hop_el, ← hg_el]
    exact le_iSup_of_le g (le_iSup_of_le hg_mem (le_iSup_of_le hg_ne le_rfl))
  · refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hne ↦ ?_
    let f : EuclideanSpace ℝ (Fin 2) → F := g ∘ rotPlanar (-φ)
    have hf_comp : f ∘ rotPlanar φ = g := by
      ext x
      simp only [f, Function.comp_apply, ← rotPlanar_symm φ,
        LinearIsometryEquiv.symm_apply_apply]
    have hf_mem : MemLp f p volume := (memLp_comp_rotPlanar_iff g p (-φ)).mpr hg
    have hf_el : eLpNorm f p volume = eLpNorm g p volume := eLpNorm_comp_rotPlanar g p (-φ)
    have hf_ne : eLpNorm f p volume ≠ 0 := by rwa [hf_el]
    have hop_eq : directionalMaximalAngleOpOn Θ g =
        (directionalMaximalAngleOpOn ((· + φ) '' Θ) f) ∘ rotPlanar φ := by
      ext x
      rw [Function.comp_apply, directionalMaximalAngleOpOn_translate hΘ, hf_comp]
    have hop_el : eLpNorm (directionalMaximalAngleOpOn Θ g) p volume =
        eLpNorm (directionalMaximalAngleOpOn ((· + φ) '' Θ) f) p volume := by
      rw [hop_eq, eLpNorm_comp_rotPlanar_ennreal]
    rw [hop_el, ← hf_el]
    exact le_iSup_of_le f (le_iSup_of_le hf_mem (le_iSup_of_le hf_ne le_rfl))

theorem isDirectionalMaximalAngleBoundedOn_translate (F : Type*) [NormedAddCommGroup F]
    {Θ : Set ℝ} {φ : ℝ}
    (hΘ : ∀ θ ∈ Θ, θ ∈ Set.Ico 0 Real.pi ∧ θ + φ ∈ Set.Ico 0 Real.pi)
    (p : ℝ≥0∞) :
    IsDirectionalMaximalAngleBoundedOn F ((· + φ) '' Θ) p ↔
      IsDirectionalMaximalAngleBoundedOn F Θ p := by
  rw [isDirectionalMaximalAngleBoundedOn_def, isDirectionalMaximalAngleBoundedOn_def,
    directionalMaximalAngleLpNormOn_translate F hΘ]

end AngleInvariance

/-! ### Monotonicity, finite-union stability, and rotation invariance of `AdmitsKakeyaTypeSets` -/

section KakeyaInvariance

lemma AdmitsKakeyaTypeSets.mono {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂)
    (hK : AdmitsKakeyaTypeSets Ω₁) : AdmitsKakeyaTypeSets Ω₂ := by
  rw [admitsKakeyaTypeSets_iff] at hK ⊢
  rcases hK with ⟨A₀, hA₀, δ, hδ_Ioo, hδ_anti, hδ_tend, R_col, hR_col, hblow⟩
  refine ⟨A₀, hA₀, δ, hδ_Ioo, hδ_anti, hδ_tend, R_col, fun n R hR ↦ ?_, hblow⟩
  have h1 := hR_col n R hR
  have hslope := h1.1
  rw [PlanarRect.hasSlopeIn_iff] at hslope ⊢
  exact ⟨⟨hslope.1, h hslope.2⟩, h1.2.1, h1.2.2⟩

private lemma exists_strictMono_subseq_of_frequently {P : ℕ → ℕ → Prop}
    (hmono : ∀ m₁ m₂ n, m₁ ≤ m₂ → P m₂ n → P m₁ n)
    (hP : ∀ m : ℕ, ∃ n ≥ m, P m n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P k (φ k) := by
  choose next hnext_ge hnext_P using hP
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hge : φ k + 1 ≤ next (φ k + 1) := hnext_ge (φ k + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) hge
  have hφ_P : ∀ k : ℕ, P k (φ k) := fun k ↦ by
    cases k with
    | zero => exact hnext_P 0
    | succ k =>
      exact hmono (k + 1) (φ k + 1) (φ (k + 1))
        (Nat.succ_le_succ (hφ_strict.id_le k)) (hnext_P (φ k + 1))
  exact ⟨φ, hφ_strict, hφ_P⟩

theorem admitsKakeyaTypeSets_union {Ω₁ Ω₂ : Set ℝ} :
    AdmitsKakeyaTypeSets (Ω₁ ∪ Ω₂) ↔
      AdmitsKakeyaTypeSets Ω₁ ∨ AdmitsKakeyaTypeSets Ω₂ := by
  constructor
  · intro hK
    rw [admitsKakeyaTypeSets_iff] at hK
    rcases hK with ⟨A₀, hA₀, δ, hδ_Ioo, hδ_anti, hδ_tend, R_col, hR_col, hblow⟩
    let R₁ : ℕ → Set PlanarRect := fun n ↦ {R ∈ R_col n | R.HasSlopeIn Ω₁}
    let R₂ : ℕ → Set PlanarRect := fun n ↦ {R ∈ R_col n | R.HasSlopeIn Ω₂}
    let ratio : (ℕ → Set PlanarRect) → ℕ → ℝ≥0∞ := fun col n ↦
      volume (⋃ R ∈ col n, (R.reach A₀ hA₀.le).toSet) / volume (⋃ R ∈ col n, R.toSet)
    have hsplit : ∀ (k : ℕ), ∃ n ≥ k,
        (k : ℝ≥0∞) ≤ ratio R₁ n ∨ (k : ℝ≥0∞) ≤ ratio R₂ n := by
      intro k
      let C : ℝ≥0 := 2 * (k : ℝ≥0)
      obtain ⟨N, hN⟩ := (hblow C).exists_forall_of_atTop
      let n := max k N
      refine ⟨n, le_max_left k N, ?_⟩
      have hn := hN n (le_max_right k N)
      set E := ⋃ R ∈ R_col n, R.toSet
      set Estar := ⋃ R ∈ R_col n, (R.reach A₀ hA₀.le).toSet
      set E₁ := ⋃ R ∈ R₁ n, R.toSet
      set E₁star := ⋃ R ∈ R₁ n, (R.reach A₀ hA₀.le).toSet
      set E₂ := ⋃ R ∈ R₂ n, R.toSet
      set E₂star := ⋃ R ∈ R₂ n, (R.reach A₀ hA₀.le).toSet
      have hE₁_le : volume E₁ ≤ volume E :=
        measure_mono (biUnion_mono (fun _ hR ↦ hR.1) fun _ _ ↦ Subset.rfl)
      have hE₂_le : volume E₂ ≤ volume E :=
        measure_mono (biUnion_mono (fun _ hR ↦ hR.1) fun _ _ ↦ Subset.rfl)
      have hEstar_sub : Estar ⊆ E₁star ∪ E₂star := by
        intro x hx
        simp only [Estar, mem_iUnion, exists_prop] at hx
        rcases hx with ⟨R, hR, hxR⟩
        have hslope := (hR_col n R hR).1
        rw [PlanarRect.hasSlopeIn_iff, mem_union] at hslope
        rcases hslope.2 with h1 | h2
        · exact Or.inl (mem_biUnion ⟨hR, (PlanarRect.hasSlopeIn_iff R Ω₁).mpr ⟨hslope.1, h1⟩⟩ hxR)
        · exact Or.inr (mem_biUnion ⟨hR, (PlanarRect.hasSlopeIn_iff R Ω₂).mpr ⟨hslope.1, h2⟩⟩ hxR)
      have hEstar_le : volume Estar ≤ volume E₁star + volume E₂star :=
        (measure_mono hEstar_sub).trans (measure_union_le E₁star E₂star)
      have htwoC : (2 : ℝ≥0∞) * (k : ℝ≥0∞) ≤ volume Estar / volume E := by
        simpa [C, Estar, E] using hn
      have hle_sum : (2 : ℝ≥0∞) * (k : ℝ≥0∞) ≤ ratio R₁ n + ratio R₂ n := by
        calc (2 : ℝ≥0∞) * (k : ℝ≥0∞)
            ≤ volume Estar / volume E := htwoC
          _ ≤ (volume E₁star + volume E₂star) / volume E :=
              ENNReal.div_le_div_right hEstar_le _
          _ = volume E₁star / volume E + volume E₂star / volume E :=
              ENNReal.add_div
          _ ≤ volume E₁star / volume E₁ + volume E₂star / volume E₂ :=
              add_le_add (ENNReal.div_le_div_left hE₁_le _)
                (ENNReal.div_le_div_left hE₂_le _)
      by_contra hboth
      rw [not_or, not_le, not_le] at hboth
      have hlt_sum : ratio R₁ n + ratio R₂ n < (k : ℝ≥0∞) + (k : ℝ≥0∞) :=
        ENNReal.add_lt_add hboth.1 hboth.2
      rw [← two_mul] at hlt_sum
      exact not_lt_of_ge hle_sum hlt_sum
    have hbranch :
        (∀ k : ℕ, ∃ n ≥ k, (k : ℝ≥0∞) ≤ ratio R₁ n) ∨
        (∀ k : ℕ, ∃ n ≥ k, (k : ℝ≥0∞) ≤ ratio R₂ n) := by
      by_contra hnot
      rw [not_or, not_forall, not_forall] at hnot
      rcases hnot with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      push Not at hk₁ hk₂
      obtain ⟨n, hn, h12⟩ := hsplit (max k₁ k₂)
      rcases h12 with h1 | h2
      · exact not_lt_of_ge ((Nat.cast_le.mpr (le_max_left k₁ k₂)).trans h1)
          (hk₁ n (le_trans (le_max_left k₁ k₂) hn))
      · exact not_lt_of_ge ((Nat.cast_le.mpr (le_max_right k₁ k₂)).trans h2)
          (hk₂ n (le_trans (le_max_right k₁ k₂) hn))
    have hmono_le : ∀ (col : ℕ → Set PlanarRect) (m₁ m₂ n : ℕ),
        m₁ ≤ m₂ → (m₂ : ℝ≥0∞) ≤ ratio col n → (m₁ : ℝ≥0∞) ≤ ratio col n :=
      fun _ _ _ _ hm h ↦ (Nat.cast_le.mpr hm).trans h
    rcases hbranch with h1 | h2
    · left
      obtain ⟨φ, hφ_strict, hφ_ratio⟩ :=
        exists_strictMono_subseq_of_frequently (hmono_le R₁) h1
      rw [admitsKakeyaTypeSets_iff]
      refine ⟨A₀, hA₀, δ ∘ φ, fun m ↦ hδ_Ioo (φ m),
        fun m n hmn ↦ hδ_anti (hφ_strict.monotone hmn),
        hδ_tend.comp hφ_strict.tendsto_atTop, R₁ ∘ φ, fun m R hR ↦ ?_, fun C ↦ ?_⟩
      · exact ⟨hR.2, (hR_col (φ m) R hR.1).2.1, (hR_col (φ m) R hR.1).2.2⟩
      · obtain ⟨K, hK⟩ := exists_nat_ge (C : ℝ)
        refine Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
        have hCK : (C : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
          have h1 : (C : ℝ) ≤ (m : ℝ) := hK.trans (Nat.cast_le.mpr hm)
          have h2 : ENNReal.ofReal (C : ℝ) ≤ ENNReal.ofReal (m : ℝ) :=
            ENNReal.ofReal_le_ofReal h1
          simpa using h2
        exact hCK.trans (hφ_ratio m)
    · right
      obtain ⟨φ, hφ_strict, hφ_ratio⟩ :=
        exists_strictMono_subseq_of_frequently (hmono_le R₂) h2
      rw [admitsKakeyaTypeSets_iff]
      refine ⟨A₀, hA₀, δ ∘ φ, fun m ↦ hδ_Ioo (φ m),
        fun m n hmn ↦ hδ_anti (hφ_strict.monotone hmn),
        hδ_tend.comp hφ_strict.tendsto_atTop, R₂ ∘ φ, fun m R hR ↦ ?_, fun C ↦ ?_⟩
      · exact ⟨hR.2, (hR_col (φ m) R hR.1).2.1, (hR_col (φ m) R hR.1).2.2⟩
      · obtain ⟨K, hK⟩ := exists_nat_ge (C : ℝ)
        refine Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
        have hCK : (C : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
          have h1 : (C : ℝ) ≤ (m : ℝ) := hK.trans (Nat.cast_le.mpr hm)
          have h2 : ENNReal.ofReal (C : ℝ) ≤ ENNReal.ofReal (m : ℝ) :=
            ENNReal.ofReal_le_ofReal h1
          simpa using h2
        exact hCK.trans (hφ_ratio m)
  · rintro (h1 | h2)
    · exact h1.mono subset_union_left
    · exact h2.mono subset_union_right

private lemma admitsKakeyaTypeSets_translate_angles_imp {Θ : Set ℝ} {φ : ℝ}
    (hΘ : ∀ θ ∈ Θ, θ ∈ Set.Ico 0 Real.pi \ {Real.pi / 2} ∧
      θ + φ ∈ Set.Ico 0 Real.pi \ {Real.pi / 2})
    (hK : AdmitsKakeyaTypeSets (Real.tan '' Θ)) :
    AdmitsKakeyaTypeSets (Real.tan '' ((· + φ) '' Θ)) := by
  have hmem_Theta : ∀ R : PlanarRect, R.HasSlopeIn (Real.tan '' Θ) → R.angle ∈ Θ := by
    intro R hslope
    rw [PlanarRect.hasSlopeIn_iff] at hslope
    rcases hslope with ⟨hne, θ, hθ, htan⟩
    have hsec := (hΘ θ hθ).1
    have heq : R.angle = θ := by
      rw [← slopeToAngle_tan R.angle_nonneg R.angle_lt_pi hne, ← htan,
        slopeToAngle_tan hsec.1.1 hsec.1.2 hsec.2]
    rwa [heq]
  rw [admitsKakeyaTypeSets_iff] at hK ⊢
  rcases hK with ⟨A₀, hA₀, δ, hδ_Ioo, hδ_anti, hδ_tend, R_col, hR_col, hblow⟩
  let R_rot : ℕ → Set PlanarRect := fun n ↦
    {R' : PlanarRect | ∃ R ∈ R_col n, ∃ (h0 : 0 ≤ R.angle + φ) (hpi : R.angle + φ < Real.pi),
      R' = R.rotate φ h0 hpi}
  refine ⟨A₀, hA₀, δ, hδ_Ioo, hδ_anti, hδ_tend, R_rot, fun n R' hR' ↦ ?_, fun C ↦ ?_⟩
  · rcases hR' with ⟨R, hR, h0, hpi, rfl⟩
    have hspec := hR_col n R hR
    have hθ : R.angle ∈ Θ := hmem_Theta R hspec.1
    have hsec := hΘ R.angle hθ
    refine ⟨?_, ?_, ?_⟩
    · rw [PlanarRect.hasSlopeIn_iff, PlanarRect.rotate_angle]
      exact ⟨hsec.2.2, R.angle + φ, ⟨R.angle, hθ, rfl⟩, rfl⟩
    · simpa [PlanarRect.rotate_length] using hspec.2.1
    · simpa [PlanarRect.rotate_width] using hspec.2.2
  · filter_upwards [hblow C] with n hn
    have hU1 : (⋃ R' ∈ R_rot n, R'.toSet) = rotPlanar φ '' (⋃ R ∈ R_col n, R.toSet) := by
      ext y
      simp only [R_rot, mem_iUnion, mem_image, exists_prop, mem_ofPred_eq]
      constructor
      · rintro ⟨R', ⟨R, hR, h0, hpi, rfl⟩, hy⟩
        rw [PlanarRect.rotate_toSet] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨R, hR, hx⟩, rfl⟩
      · rintro ⟨x, ⟨R, hR, hx⟩, rfl⟩
        have hθ : R.angle ∈ Θ := hmem_Theta R (hR_col n R hR).1
        have h0 := (hΘ R.angle hθ).2.1.1
        have hpi := (hΘ R.angle hθ).2.1.2
        refine ⟨R.rotate φ h0 hpi, ⟨R, hR, h0, hpi, rfl⟩, ?_⟩
        rw [PlanarRect.rotate_toSet]
        exact ⟨x, hx, rfl⟩
    have hU2 : (⋃ R' ∈ R_rot n, (R'.reach A₀ hA₀.le).toSet) =
        rotPlanar φ '' (⋃ R ∈ R_col n, (R.reach A₀ hA₀.le).toSet) := by
      ext y
      simp only [R_rot, mem_iUnion, mem_image, exists_prop, mem_ofPred_eq]
      constructor
      · rintro ⟨R', ⟨R, hR, h0, hpi, rfl⟩, hy⟩
        rw [PlanarRect.rotate_reach_toSet] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨R, hR, hx⟩, rfl⟩
      · rintro ⟨x, ⟨R, hR, hx⟩, rfl⟩
        have hθ : R.angle ∈ Θ := hmem_Theta R (hR_col n R hR).1
        have h0 := (hΘ R.angle hθ).2.1.1
        have hpi := (hΘ R.angle hθ).2.1.2
        refine ⟨R.rotate φ h0 hpi, ⟨R, hR, h0, hpi, rfl⟩, ?_⟩
        rw [PlanarRect.rotate_reach_toSet]
        exact ⟨x, hx, rfl⟩
    rw [hU1, hU2, rotPlanar_volume_image, rotPlanar_volume_image]
    exact hn

theorem admitsKakeyaTypeSets_translate_angles {Θ : Set ℝ} {φ : ℝ}
    (hΘ : ∀ θ ∈ Θ, θ ∈ Set.Ico 0 Real.pi \ {Real.pi / 2} ∧
      θ + φ ∈ Set.Ico 0 Real.pi \ {Real.pi / 2}) :
    AdmitsKakeyaTypeSets (Real.tan '' ((· + φ) '' Θ)) ↔
      AdmitsKakeyaTypeSets (Real.tan '' Θ) := by
  constructor
  · intro hK
    have hΘ' : ∀ ψ ∈ (· + φ) '' Θ, ψ ∈ Set.Ico 0 Real.pi \ {Real.pi / 2} ∧
        ψ + (-φ) ∈ Set.Ico 0 Real.pi \ {Real.pi / 2} := by
      rintro ψ ⟨θ, hθ, rfl⟩
      simpa using And.symm (hΘ θ hθ)
    have himg : (· + (-φ)) '' ((· + φ) '' Θ) = Θ := by
      ext θ
      simp
    have hres := admitsKakeyaTypeSets_translate_angles_imp hΘ' hK
    rwa [himg] at hres
  · exact admitsKakeyaTypeSets_translate_angles_imp hΘ

end KakeyaInvariance

/-! ### Four-quadrant normalization to `[0, 1]` -/

section QuadrantNormalization

/-- The `n`-th angular sector (`n ∈ {0, 1, 2, 3}`) intersecting `Θ` with
`[n * π / 4, (n + 1) * π / 4]`. -/
def quadrantAngleSector (Θ : Set ℝ) (n : Fin 4) : Set ℝ :=
  {θ ∈ Θ | (n.1 : ℝ) * (Real.pi / 4) ≤ θ ∧ θ ≤ ((n.1 : ℝ) + 1) * (Real.pi / 4)}

lemma quadrantAngleSector_def (Θ : Set ℝ) (n : Fin 4) :
    quadrantAngleSector Θ n =
      {θ ∈ Θ | (n.1 : ℝ) * (Real.pi / 4) ≤ θ ∧ θ ≤ ((n.1 : ℝ) + 1) * (Real.pi / 4)} := by
  rfl

@[simp]
lemma mem_quadrantAngleSector_iff (Θ : Set ℝ) (n : Fin 4) (θ : ℝ) :
    θ ∈ quadrantAngleSector Θ n ↔
      θ ∈ Θ ∧ (n.1 : ℝ) * (Real.pi / 4) ≤ θ ∧ θ ≤ ((n.1 : ℝ) + 1) * (Real.pi / 4) := by
  rfl

/-- Normalized slope subset in `[0, 1]` obtained by rotating the `n`-th angular sector of
`slopeToAngle '' Ω` by `-n * π / 4`. -/
noncomputable def quadrantNormalizedSlopes (Ω : Set ℝ) (n : Fin 4) : Set ℝ :=
  Real.tan ''
    ((fun θ ↦ θ + (-(n.1 : ℝ) * (Real.pi / 4))) ''
      quadrantAngleSector (slopeToAngle '' Ω) n)

lemma quadrantNormalizedSlopes_def (Ω : Set ℝ) (n : Fin 4) :
    quadrantNormalizedSlopes Ω n =
      Real.tan ''
        ((fun θ ↦ θ + (-(n.1 : ℝ) * (Real.pi / 4))) ''
          quadrantAngleSector (slopeToAngle '' Ω) n) := by
  rfl

private lemma quadrantAngleSector_shift_mem (Ω : Set ℝ) (n : Fin 4) {θ : ℝ}
    (hθ : θ ∈ quadrantAngleSector (slopeToAngle '' Ω) n) :
    θ ∈ Set.Ico 0 Real.pi \ {Real.pi / 2} ∧
      θ + (-(n.1 : ℝ) * (Real.pi / 4)) ∈ Set.Icc 0 (Real.pi / 4) := by
  rcases hθ with ⟨⟨s, _, rfl⟩, hlo, hhi⟩
  have hn_nonneg : (0 : ℝ) ≤ (n.1 : ℝ) := Nat.cast_nonneg n.1
  have hn_le : (n.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast (by omega : n.1 + 1 ≤ 4)
  refine ⟨⟨⟨slopeToAngle_nonneg s, slopeToAngle_lt_pi s⟩, slopeToAngle_ne_pi_div_two s⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma tan_mem_Icc_zero_one_of_mem_Icc_pi_div_four {α : ℝ}
    (hα : α ∈ Set.Icc 0 (Real.pi / 4)) :
    Real.tan α ∈ Set.Icc 0 1 := by
  have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have h0 : 0 ≤ Real.tan α :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα.1 (hα.2.trans hpi4_lt.le)
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2.trans_lt hpi4_lt⟩
  have hsin_le : Real.sin α ≤ Real.cos α := by
    have hsin_le1 : Real.sin α ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, hα.1]) hpi4_lt.le hα.2
    have hcos_ge1 : Real.cos (Real.pi / 4) ≤ Real.cos α :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα.1 (by linarith [Real.pi_pos, hα.2]) hα.2
    rw [Real.sin_pi_div_four] at hsin_le1
    rw [Real.cos_pi_div_four] at hcos_ge1
    exact hsin_le1.trans hcos_ge1
  rw [Real.tan_eq_sin_div_cos] at h0 ⊢
  exact ⟨h0, (div_le_one hcos_pos).mpr hsin_le⟩

/-- Every normalized quadrant slope set `quadrantNormalizedSlopes Ω n` is contained in `[0, 1]`. -/
theorem quadrantNormalizedSlopes_subset_Icc (Ω : Set ℝ) (n : Fin 4) :
    quadrantNormalizedSlopes Ω n ⊆ Set.Icc 0 1 := by
  rintro s ⟨α, ⟨θ, hθ, rfl⟩, rfl⟩
  exact tan_mem_Icc_zero_one_of_mem_Icc_pi_div_four (quadrantAngleSector_shift_mem Ω n hθ).2

private lemma slopeToAngle_image_quadrantNormalizedSlopes (Ω : Set ℝ) (n : Fin 4) :
    slopeToAngle '' quadrantNormalizedSlopes Ω n =
      (fun θ ↦ θ + (-(n.1 : ℝ) * (Real.pi / 4))) ''
        quadrantAngleSector (slopeToAngle '' Ω) n := by
  ext α
  simp only [quadrantNormalizedSlopes_def, mem_image]
  constructor
  · rintro ⟨s, ⟨β, ⟨θ, hθ, rfl⟩, rfl⟩, rfl⟩
    have hβ := (quadrantAngleSector_shift_mem Ω n hθ).2
    have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hpi_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
    rw [slopeToAngle_tan hβ.1 (hβ.2.trans_lt hpi_lt) (hβ.2.trans_lt hpi4_lt).ne]
    exact ⟨θ, hθ, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨Real.tan (θ + -(n.1 : ℝ) * (Real.pi / 4)), ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩, ?_⟩
    have hβ := (quadrantAngleSector_shift_mem Ω n hθ).2
    have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hpi_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
    exact slopeToAngle_tan hβ.1 (hβ.2.trans_lt hpi_lt) (hβ.2.trans_lt hpi4_lt).ne

private lemma tan_image_quadrantAngleSector_eq (Ω : Set ℝ) (n : Fin 4) :
    Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) n =
      {s ∈ Ω | (n.1 : ℝ) * (Real.pi / 4) ≤ slopeToAngle s ∧
        slopeToAngle s ≤ ((n.1 : ℝ) + 1) * (Real.pi / 4)} := by
  ext s
  simp only [mem_image, mem_quadrantAngleSector_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, ⟨⟨s', hs', rfl⟩, hlo, hhi⟩, rfl⟩
    rw [tan_slopeToAngle]
    exact ⟨hs', hlo, hhi⟩
  · rintro ⟨hs, hlo, hhi⟩
    exact ⟨slopeToAngle s, ⟨⟨s, hs, rfl⟩, hlo, hhi⟩, tan_slopeToAngle s⟩

private lemma eq_biUnion_quadrantNormalizedSlopes_unrotated (Ω : Set ℝ) :
    Ω = ⋃ n : Fin 4, Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) n := by
  ext s
  simp only [mem_iUnion, tan_image_quadrantAngleSector_eq, mem_ofPred_eq]
  constructor
  · intro hs
    have h0 := slopeToAngle_nonneg s
    have hpi := slopeToAngle_lt_pi s
    by_cases h1 : slopeToAngle s ≤ 1 * (Real.pi / 4)
    · exact ⟨0, hs, by simpa using h0, by simpa using h1⟩
    · by_cases h2 : slopeToAngle s ≤ 2 * (Real.pi / 4)
      · exact ⟨1, hs, by norm_num; linarith, by norm_num; linarith⟩
      · by_cases h3 : slopeToAngle s ≤ 3 * (Real.pi / 4)
        · exact ⟨2, hs, by norm_num; linarith, by norm_num; linarith⟩
        · exact ⟨3, hs, by norm_num; linarith, by norm_num; linarith⟩
  · rintro ⟨_, hs, _, _⟩
    exact hs

private lemma slopeToAngle_image_eq_biUnion (Ω : Set ℝ) :
    slopeToAngle '' Ω = ⋃ n : Fin 4, quadrantAngleSector (slopeToAngle '' Ω) n := by
  ext θ
  simp only [mem_iUnion, mem_quadrantAngleSector_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h0 := slopeToAngle_nonneg s
    have hpi := slopeToAngle_lt_pi s
    by_cases h1 : slopeToAngle s ≤ 1 * (Real.pi / 4)
    · exact ⟨0, ⟨s, hs, rfl⟩, by simpa using h0, by simpa using h1⟩
    · by_cases h2 : slopeToAngle s ≤ 2 * (Real.pi / 4)
      · exact ⟨1, ⟨s, hs, rfl⟩, by norm_num; linarith, by norm_num; linarith⟩
      · by_cases h3 : slopeToAngle s ≤ 3 * (Real.pi / 4)
        · exact ⟨2, ⟨s, hs, rfl⟩, by norm_num; linarith, by norm_num; linarith⟩
        · exact ⟨3, ⟨s, hs, rfl⟩, by norm_num; linarith, by norm_num; linarith⟩
  · rintro ⟨_, hθ, _, _⟩
    exact hθ

private lemma forall_fin4_iff {P : Fin 4 → Prop} :
    (∀ n : Fin 4, P n) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ n
    fin_cases n <;> assumption

private lemma exists_fin4_iff {P : Fin 4 → Prop} :
    (∃ n : Fin 4, P n) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨n, hn⟩
    fin_cases n
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr (Or.inl hn))
    · exact Or.inr (Or.inr (Or.inr hn))
  · rintro (h0 | h1 | h2 | h3)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩

/-- Four-quadrant reduction for `IsLineMaximalBoundedOn`: `D_Ω` is `L^p`-bounded (`p < ∞`) if and
only if it is `L^p`-bounded on each of the four normalized slope sets
`quadrantNormalizedSlopes Ω n ⊆ [0, 1]`. -/
theorem isLineMaximalBoundedOn_iff_forall_quadrant (F : Type*) [NormedAddCommGroup F]
    (Ω : Set ℝ) {p : ℝ≥0∞} (hp_top : p < ⊤) :
    IsLineMaximalBoundedOn F Ω p ↔
      ∀ n : Fin 4, IsLineMaximalBoundedOn F (quadrantNormalizedSlopes Ω n) p := by
  rw [isLineMaximalBoundedOn_iff_angleBoundedOn, slopeToAngle_image_eq_biUnion]
  have hunion4 : (⋃ n : Fin 4, quadrantAngleSector (slopeToAngle '' Ω) n) =
      quadrantAngleSector (slopeToAngle '' Ω) 0 ∪
        (quadrantAngleSector (slopeToAngle '' Ω) 1 ∪
          (quadrantAngleSector (slopeToAngle '' Ω) 2 ∪
            quadrantAngleSector (slopeToAngle '' Ω) 3)) := by
    ext θ
    simp only [mem_iUnion, mem_union, exists_fin4_iff]
  rw [hunion4, isLineMaximalAngleBoundedOn_union hp_top,
    isLineMaximalAngleBoundedOn_union hp_top, isLineMaximalAngleBoundedOn_union hp_top,
    forall_fin4_iff]
  have hsect : ∀ n : Fin 4,
      IsLineMaximalAngleBoundedOn F (quadrantAngleSector (slopeToAngle '' Ω) n) p ↔
        IsLineMaximalBoundedOn F (quadrantNormalizedSlopes Ω n) p := fun n ↦ by
    rw [isLineMaximalBoundedOn_iff_angleBoundedOn, slopeToAngle_image_quadrantNormalizedSlopes,
      isLineMaximalAngleBoundedOn_translate]
  simp only [hsect]

/-- Four-quadrant reduction for `IsCenteredDirectionalMaximalBoundedOn`: `M_Ω` is `L^p`-bounded
if and only if it is `L^p`-bounded on each of the four normalized slope sets
`quadrantNormalizedSlopes Ω n ⊆ [0, 1]`. -/
theorem isCenteredDirectionalMaximalBoundedOn_iff_forall_quadrant (F : Type*)
    [NormedAddCommGroup F] (Ω : Set ℝ) (p : ℝ≥0∞) :
    IsCenteredDirectionalMaximalBoundedOn F Ω p ↔
      ∀ n : Fin 4, IsCenteredDirectionalMaximalBoundedOn F (quadrantNormalizedSlopes Ω n) p := by
  simp only [isCenteredDirectionalMaximalBoundedOn_iff,
    isDirectionalMaximalBoundedOn_iff_angleBoundedOn]
  rw [slopeToAngle_image_eq_biUnion]
  have hunion4 : (⋃ n : Fin 4, quadrantAngleSector (slopeToAngle '' Ω) n) =
      quadrantAngleSector (slopeToAngle '' Ω) 0 ∪
        (quadrantAngleSector (slopeToAngle '' Ω) 1 ∪
          (quadrantAngleSector (slopeToAngle '' Ω) 2 ∪
            quadrantAngleSector (slopeToAngle '' Ω) 3)) := by
    ext θ
    simp only [mem_iUnion, mem_union, exists_fin4_iff]
  rw [hunion4, isDirectionalMaximalAngleBoundedOn_union,
    isDirectionalMaximalAngleBoundedOn_union, isDirectionalMaximalAngleBoundedOn_union,
    forall_fin4_iff]
  have hsect : ∀ n : Fin 4,
      IsDirectionalMaximalAngleBoundedOn F (quadrantAngleSector (slopeToAngle '' Ω) n) p ↔
        IsDirectionalMaximalAngleBoundedOn F
          (slopeToAngle '' quadrantNormalizedSlopes Ω n) p := fun n ↦ by
    rw [slopeToAngle_image_quadrantNormalizedSlopes]
    refine (isDirectionalMaximalAngleBoundedOn_translate F (fun θ hθ ↦ ?_) p).symm
    have hs := quadrantAngleSector_shift_mem Ω n hθ
    exact ⟨⟨hs.1.1.1, hs.1.1.2⟩,
      ⟨hs.2.1, hs.2.2.trans_lt (by linarith [Real.pi_pos])⟩⟩
  simp only [hsect]

/-- Four-quadrant reduction for `AdmitsKakeyaTypeSets`: `Ω` admits Kakeya-type sets if and only if
at least one of the four normalized slope sets `quadrantNormalizedSlopes Ω n ⊆ [0, 1]` admits
Kakeya-type sets. -/
theorem admitsKakeyaTypeSets_iff_exists_quadrant (Ω : Set ℝ) :
    AdmitsKakeyaTypeSets Ω ↔
      ∃ n : Fin 4, AdmitsKakeyaTypeSets (quadrantNormalizedSlopes Ω n) := by
  conv_lhs => rw [eq_biUnion_quadrantNormalizedSlopes_unrotated Ω]
  have hunion4 : (⋃ n : Fin 4, Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) n) =
      (Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) 0) ∪
        ((Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) 1) ∪
          ((Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) 2) ∪
            (Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) 3))) := by
    ext s
    simp only [mem_iUnion, mem_union, exists_fin4_iff]
  rw [hunion4, admitsKakeyaTypeSets_union, admitsKakeyaTypeSets_union,
    admitsKakeyaTypeSets_union, exists_fin4_iff]
  have hsect : ∀ n : Fin 4,
      AdmitsKakeyaTypeSets (Real.tan '' quadrantAngleSector (slopeToAngle '' Ω) n) ↔
        AdmitsKakeyaTypeSets (quadrantNormalizedSlopes Ω n) := fun n ↦ by
    rw [quadrantNormalizedSlopes_def]
    refine (admitsKakeyaTypeSets_translate_angles fun θ hθ ↦ ?_).symm
    have hs := quadrantAngleSector_shift_mem Ω n hθ
    have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hpi_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
    exact ⟨hs.1, ⟨⟨hs.2.1, hs.2.2.trans_lt hpi_lt⟩, (hs.2.2.trans_lt hpi4_lt).ne⟩⟩
  simp only [hsect]

end QuadrantNormalization

end MeasureTheory
