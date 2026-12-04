module

public import PaperLib.Geometry.Convex.MixedVolume.CosineTransform
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

import PaperLib.Geometry.Convex.ConvexJoin
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Aleksandrov's Continuous Projection Theorem and Sharpness Witnesses

This module proves Aleksandrov's continuous projection theorem in all dimensions $n \ne 1$ and
establishes exact witness and hypothesis-sharpness results on the unit ball and in $\mathbb{R}^3$:

1. **Aleksandrov's projection theorem**:
   `ConvexBody.eq_of_projArea_eq` ($n \ge 2$) and `ConvexBody.eq_of_projArea_eq_of_ne_one`
   ($n \ne 1$) show that two origin-symmetric convex bodies with nonempty interior and equal
   hyperplane projection areas in every unit direction coincide, combining cosine-transform
   injectivity (`MeasureTheory.eq_of_map_neg_eq_of_forall_integral_abs_inner_eq`) with Minkowski's
   uniqueness theorem (`ConvexBody.exists_vadd_eq_of_areaMeasure_eq`) and support-function evenness.
2. **Unit-ball projection area and $n = 3$ sharpness witness**:
   `ConvexBody.projArea_unitBall` evaluates `(unitBall n).projArea u = ‖u‖ * unitBallVol (n - 1)`
   for all $n \in \mathbb{N}$, and `ConvexBody.exists_isOriginSymmetric_ne_of_projArea_eq_fin_three`
   exhibits two distinct origin-symmetric planar bodies in
   $\mathbb{R}^2 \times \{0\} \subset \mathbb{R}^3$ (the unit disk and centered square of area
   $\pi$) with identical projection areas in every unit direction, demonstrating sharpness of the
   nonempty-interior hypothesis for $n \ge 3$.

## Main declarations

- `ConvexBody.eq_of_projArea_eq`, `ConvexBody.eq_of_projArea_eq_of_ne_one`: Aleksandrov's
  continuous projection theorem.
- `ConvexBody.projArea_unitBall`, `ConvexBody.exists_isOriginSymmetric_ne_of_projArea_eq_fin_three`:
  unit-ball projection area and sharpness of nonempty interior in $\mathbb{R}^3$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Section 1: Aleksandrov's Continuous Projection Theorem -/

namespace ConvexBody

section AleksandrovProjection

/-- **Aleksandrov's Projection Theorem** ($2 \le n$): two origin-symmetric convex bodies
`K, L` in `EuclideanSpace ℝ (Fin n)` with nonempty interiors and equal projection areas
`K.projArea u = L.projArea u` in every unit direction `u ∈ S^{n-1}` are equal. -/
theorem eq_of_projArea_eq {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK_symm : K.IsOriginSymmetric) (hL_symm : L.IsOriginSymmetric)
    (hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hproj : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → K.projArea u = L.projArea u) :
    K = L := by
  have hcos : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.1, u.1⟫| ∂areaMeasure (n - 1) K =
        ∫ u, |⟪v.1, u.1⟫| ∂areaMeasure (n - 1) L := by
    intro v
    rw [← two_mul_projArea_eq_integral_abs_inner_areaMeasure K v.1,
      ← two_mul_projArea_eq_integral_abs_inner_areaMeasure L v.1,
      hproj v.1 (mem_sphere_zero_iff_norm.mp v.2)]
  have harea : areaMeasure (n - 1) K = areaMeasure (n - 1) L :=
    MeasureTheory.eq_of_map_neg_eq_of_forall_integral_abs_inner_eq
      (areaMeasure_map_neg_of_isOriginSymmetric (n - 1) hK_symm)
      (areaMeasure_map_neg_of_isOriginSymmetric (n - 1) hL_symm) hcos
  obtain ⟨v, hv⟩ := exists_vadd_eq_of_areaMeasure_eq hn hK_int hL_int harea
  have hv_zero : v = 0 := by
    have hpos := calc L.innerSupportFun v
        = (v +ᵥ K).innerSupportFun v := by rw [hv]
      _ = ⟪v, v⟫ + K.innerSupportFun v := K.innerSupportFun_vadd v v
    have hneg := calc L.innerSupportFun (-v)
        = (v +ᵥ K).innerSupportFun (-v) := by rw [hv]
      _ = ⟪v, -v⟫ + K.innerSupportFun (-v) := K.innerSupportFun_vadd v (-v)
      _ = K.innerSupportFun v - ⟪v, v⟫ := by
          rw [hK_symm.innerSupportFun_neg, inner_neg_right]; ring
    rw [hL_symm.innerSupportFun_neg] at hneg
    have hvv : ⟪v, v⟫ = 0 := by linarith
    exact inner_self_eq_zero.mp hvv
  rw [← hv, hv_zero, zero_vadd]

/-- **Aleksandrov's Projection Theorem** (all dimensions `n ≠ 1`): two origin-symmetric convex
bodies `K, L` in `EuclideanSpace ℝ (Fin n)` with nonempty interiors and equal projection areas
in every unit direction are equal. -/
theorem eq_of_projArea_eq_of_ne_one {n : ℕ} (hn : n ≠ 1)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK_symm : K.IsOriginSymmetric) (hL_symm : L.IsOriginSymmetric)
    (hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hproj : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → K.projArea u = L.projArea u) :
    K = L := by
  match n with
  | 0 => exact eq_of_projArea_eq_fin_zero K L
  | 1 => exact absurd rfl hn
  | m + 2 => exact eq_of_projArea_eq (by omega) hK_symm hL_symm hK_int hL_int hproj

end AleksandrovProjection

/-! ### Section 2: Unit-Ball Projection Area and Sharpness Witness in $\mathbb{R}^3$ -/

section Witnesses

/-- For every `n` and `u ∈ EuclideanSpace ℝ (Fin n)`, the projection area of the unit ball
equals `‖u‖ * unitBallVol (n - 1)`. -/
@[simp]
theorem projArea_unitBall {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (unitBall n).projArea u = ‖u‖ * unitBallVol (n - 1) := by
  by_cases hu : u = 0
  · subst hu; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hu_eq : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hu_pos.ne']
  calc (unitBall n).projArea u
      = (unitBall n).projArea (‖u‖ • u₀) := by rw [← hu_eq]
    _ = ‖u‖ * (unitBall n).projArea u₀ := by rw [projArea_smul, abs_of_pos hu_pos]
    _ = ‖u‖ * (unitBall n).projVol (orthHyperplaneProj hu₀) := by
        rw [projVol_orthHyperplaneProj_eq_projArea (unitBall n) hu₀]
    _ = ‖u‖ * unitBallVol (n - 1) := by
        rw [unitBall_def, projVol_closedBall, one_pow, mul_one]

private noncomputable def embedTwoToThree :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0, x 1, 0]
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp

private lemma embedTwoToThree_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    embedTwoToThree x 2 = 0 := rfl

private noncomputable def unitE2Fin3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma norm_unitE2Fin3 : ‖unitE2Fin3‖ = 1 := by
  rw [unitE2Fin3, PiLp.norm_single, norm_one]

private lemma orth_unitE2Fin3_apply_two (y : (ℝ ∙ unitE2Fin3)ᗮ) :
    (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  rw [PiLp.inner_apply] at h0
  simpa [Fin.sum_univ_three, unitE2Fin3] using h0

private noncomputable def embedTwoToThreeOrth :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ unitE2Fin3)ᗮ where
  toFun x := ⟨embedTwoToThree x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
    rw [PiLp.inner_apply]; simp [unitE2Fin3, embedTwoToThree]⟩
  invFun y := WithLp.toLp 2 ![y.1 0, y.1 1]
  left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> rfl
  right_inv y := Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun i ↦ by
    fin_cases i <;> simp [embedTwoToThree, orth_unitE2Fin3_apply_two y]
  map_add' x y := Subtype.ext (embedTwoToThree.map_add x y)
  map_smul' c x := Subtype.ext (embedTwoToThree.map_smul c x)
  norm_map' x := embedTwoToThree.norm_map x

private lemma volume_real_embedTwoToThree_map (M₀ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        ((M₀.map embedTwoToThree.toContinuousLinearMap :
          ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set _) = 0 := by
  let M := M₀.map embedTwoToThree.toContinuousLinearMap
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) (M : Set _) = 0 := by
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection unitE2Fin3 norm_unitE2Fin3
      M.isCompact.measurableSet.nullMeasurableSet]
    have hae : (fun h : ℝ ↦ (volume : Measure (ℝ ∙ unitE2Fin3)ᗮ)
        {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : EuclideanSpace ℝ (Fin 3)) + h • unitE2Fin3 ∈
          (M : Set _)}) =ᵐ[volume] fun _ ↦ 0 := by
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨({0} : Set ℝ)ᶜ, ?_, fun h hh ↦ ?_⟩
      · rw [mem_ae_iff, compl_compl, measure_singleton]
      · have hempty :
            {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : EuclideanSpace ℝ (Fin 3)) + h • unitE2Fin3 ∈
              (M : Set _)} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro hy; rw [coe_map, Set.mem_image] at hy
          rcases hy with ⟨x, _, hxy⟩
          have hc := congrFun (congrArg WithLp.ofLp hxy) 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orth_unitE2Fin3_apply_two y,
            zero_add, unitE2Fin3, PiLp.single_apply, Fin.isValue, ite_true, mul_one,
            LinearIsometry.coe_toContinuousLinearMap, embedTwoToThree_apply_two] at hc
          exact hh (Set.mem_singleton_iff.mpr hc.symm)
        change (volume : Measure (ℝ ∙ unitE2Fin3)ᗮ)
          {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : EuclideanSpace ℝ (Fin 3)) + h • unitE2Fin3 ∈
            (M : Set _)} = 0
        rw [hempty, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_zero]
  change (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (M : Set _) = 0
  rw [Measure.real, hvol, ENNReal.toReal_zero]

private lemma projArea_embedTwoToThree_map
    (M₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    (M₀.map embedTwoToThree.toContinuousLinearMap).projArea u =
      |u 2| * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M₀ : Set _) := by
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let M := M₀.map embedTwoToThree.toContinuousLinearMap
  change M.projArea u = _
  have hsteiner := volume_real_add_smul_symmSegment M hu (orthHyperplaneProj_apply_self hu)
    zero_le_one
  rw [one_smul, volume_real_embedTwoToThree_map M₀, zero_add, mul_one,
    projVol_orthHyperplaneProj_eq_projArea M hu] at hsteiner
  by_cases hu2 : u 2 = 0
  · have hvol0 : (volume : Measure E₃) ((M + symmSegment u : ConvexBody E₃) : Set E₃) = 0 := by
      rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection unitE2Fin3 norm_unitE2Fin3
        (M + symmSegment u).isCompact.measurableSet.nullMeasurableSet]
      have hae : (fun h : ℝ ↦ (volume : Measure (ℝ ∙ unitE2Fin3)ᗮ)
          {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : E₃) + h • unitE2Fin3 ∈
            ((M + symmSegment u : ConvexBody E₃) : Set E₃)}) =ᵐ[volume] fun _ ↦ 0 := by
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨({0} : Set ℝ)ᶜ, ?_, fun h hh ↦ ?_⟩
        · rw [mem_ae_iff, compl_compl, measure_singleton]
        · have hempty :
              {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : E₃) + h • unitE2Fin3 ∈
                ((M + symmSegment u : ConvexBody E₃) : Set E₃)} = ∅ := by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro hmem
            rw [coe_add, Set.mem_add] at hmem
            rcases hmem with ⟨_, hw, _, hs_mem, hxy⟩
            rw [coe_map, Set.mem_image] at hw
            rw [coe_symmSegment, Set.mem_image] at hs_mem
            rcases hw with ⟨x, _, rfl⟩
            rcases hs_mem with ⟨s, _, rfl⟩
            have hc : (embedTwoToThree x + s • u) 2 = ((y : E₃) + h • unitE2Fin3) 2 :=
              congrFun (congrArg WithLp.ofLp hxy) 2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orth_unitE2Fin3_apply_two y,
              zero_add, unitE2Fin3, PiLp.single_apply, Fin.isValue, ite_true, mul_one,
              embedTwoToThree_apply_two, hu2, mul_zero] at hc
            exact hh (Set.mem_singleton_iff.mpr hc.symm)
          change (volume : Measure (ℝ ∙ unitE2Fin3)ᗮ)
            {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : E₃) + h • unitE2Fin3 ∈
              ((M + symmSegment u : ConvexBody E₃) : Set E₃)} = 0
          rw [hempty, measure_empty]
      rw [lintegral_congr_ae hae, lintegral_zero]
    have h0 : 2 * M.projArea u = 0 := by rw [← hsteiner, Measure.real, hvol0, ENNReal.toReal_zero]
    have hproj0 : M.projArea u = 0 := by linarith
    simp [M, hproj0, hu2]
  let u_perp : (ℝ ∙ unitE2Fin3)ᗮ :=
    ⟨u - (u 2) • unitE2Fin3, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitE2Fin3,
        one_pow, mul_one, PiLp.inner_apply]; simp [unitE2Fin3]⟩
  have hslice_eq (h : ℝ) :
      {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : E₃) + h • unitE2Fin3 ∈
          ((M + symmSegment u : ConvexBody E₃) : Set E₃)} =
        if h ∈ Set.Icc (-|u 2|) |u 2| then
          ((h / u 2) • u_perp) +ᵥ (embedTwoToThreeOrth '' (M₀ : Set (EuclideanSpace ℝ (Fin 2))))
        else ∅ := by
    have hdecomp_u : u = (u_perp : E₃) + (u 2) • unitE2Fin3 := by simp [u_perp, sub_add_cancel]
    have hcoe (x : EuclideanSpace ℝ (Fin 2)) :
        (embedTwoToThreeOrth x : E₃) = embedTwoToThree x := rfl
    by_cases hh : h ∈ Set.Icc (-|u 2|) |u 2|
    · simp only [hh, ite_true]
      ext y
      simp only [Set.mem_ofPred_eq, coe_add, Set.mem_add, Set.mem_image, coe_symmSegment,
        Set.mem_Icc, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨w, hw, _, ⟨s, ⟨hs1, hs2⟩, rfl⟩, hxy⟩
        rw [coe_map, Set.mem_image] at hw
        rcases hw with ⟨x, hx, rfl⟩
        have hc : (embedTwoToThree x + s • u) 2 = ((y : E₃) + h • unitE2Fin3) 2 :=
          congrFun (congrArg WithLp.ofLp hxy) 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orth_unitE2Fin3_apply_two y,
          zero_add, unitE2Fin3, PiLp.single_apply, Fin.isValue, ite_true, mul_one,
          embedTwoToThree_apply_two] at hc
        have hs_eq : s = h / u 2 := (eq_div_iff hu2).mpr hc
        refine ⟨embedTwoToThreeOrth x, ⟨x, hx, rfl⟩, Subtype.ext ?_⟩
        have hxy' : embedTwoToThree x + s • u = (y : E₃) + h • unitE2Fin3 := hxy
        calc (h / u 2) • (u_perp : E₃) + (embedTwoToThreeOrth x : E₃)
            = s • (u - (u 2) • unitE2Fin3) + embedTwoToThree x := by rw [← hs_eq, hcoe]
          _ = (embedTwoToThree x + s • u) - (s * u 2) • unitE2Fin3 := by
              rw [smul_sub, smul_smul]; abel
          _ = ((y : E₃) + h • unitE2Fin3) - h • unitE2Fin3 := by rw [hxy', hc]
          _ = y := add_sub_cancel_right _ _
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy_eq⟩
        have hs_le : |h / u 2| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.mpr hu2)]; exact abs_le.mpr hh
        refine ⟨embedTwoToThree x, SetLike.mem_coe.mp (by rw [coe_map]; exact ⟨x, hx, rfl⟩),
          (h / u 2) • u, ⟨h / u 2, abs_le.mp hs_le, rfl⟩, ?_⟩
        have hy_val : (y : E₃) = (h / u 2) • (u_perp : E₃) + embedTwoToThree x := by
          simpa [hcoe] using congrArg Subtype.val hy_eq.symm
        calc embedTwoToThree x + (h / u 2) • u
            = embedTwoToThree x + (h / u 2) • ((u_perp : E₃) + (u 2) • unitE2Fin3) := by
                rw [← hdecomp_u]
          _ = ((h / u 2) • (u_perp : E₃) + embedTwoToThree x) +
                ((h / u 2) * u 2) • unitE2Fin3 := by rw [smul_add, smul_smul]; abel
          _ = (y : E₃) + h • unitE2Fin3 := by rw [← hy_val, div_mul_cancel₀ h hu2]
    · simp only [hh, ite_false]
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, coe_add,
        Set.mem_add, Set.mem_image, coe_symmSegment, Set.mem_Icc]
      rintro ⟨w, hw, _, ⟨s, ⟨hs1, hs2⟩, rfl⟩, hxy⟩
      rw [coe_map, Set.mem_image] at hw
      rcases hw with ⟨x, _, rfl⟩
      have hc : (embedTwoToThree x + s • u) 2 = ((y : E₃) + h • unitE2Fin3) 2 :=
        congrFun (congrArg WithLp.ofLp hxy) 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orth_unitE2Fin3_apply_two y,
        zero_add, unitE2Fin3, PiLp.single_apply, Fin.isValue, ite_true, mul_one,
        embedTwoToThree_apply_two] at hc
      have hbound : |h| ≤ |u 2| := by
        rw [← hc, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hs1, hs2⟩)
      exact hh (abs_le.mp hbound)
  have hvol_slice (h : ℝ) :
      (volume : Measure (ℝ ∙ unitE2Fin3)ᗮ)
          {y : (ℝ ∙ unitE2Fin3)ᗮ | (y : E₃) + h • unitE2Fin3 ∈
            ((M + symmSegment u : ConvexBody E₃) : Set E₃)} =
        (Set.Icc (-|u 2|) |u 2|).indicator
          (fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin 2))) (M₀ : Set _)) h := by
    rw [hslice_eq h]
    by_cases hh : h ∈ Set.Icc (-|u 2|) |u 2|
    · simp only [hh, ite_true, Set.indicator_of_mem hh, measure_vadd]
      have himg : embedTwoToThreeOrth '' (M₀ : Set (EuclideanSpace ℝ (Fin 2))) =
          embedTwoToThreeOrth.symm ⁻¹' (M₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
        embedTwoToThreeOrth.toEquiv.image_eq_preimage_symm _
      rw [himg, embedTwoToThreeOrth.symm.measurePreserving.measure_preimage
          M₀.isCompact.measurableSet.nullMeasurableSet]
    · simp only [hh, ite_false, Set.indicator_of_notMem hh, measure_empty]
  have hvol_total :
      (volume : Measure E₃) ((M + symmSegment u : ConvexBody E₃) : Set E₃) =
        ENNReal.ofReal (2 * |u 2|) *
          (volume : Measure (EuclideanSpace ℝ (Fin 2))) (M₀ : Set _) := by
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection unitE2Fin3 norm_unitE2Fin3
      (M + symmSegment u).isCompact.measurableSet.nullMeasurableSet]
    simp_rw [hvol_slice, lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Real.volume_Icc]
    rw [show |u 2| - -|u 2| = 2 * |u 2| by ring, mul_comm]
  have hvol_real :
      (volume : Measure E₃).real ((M + symmSegment u : ConvexBody E₃) : Set E₃) =
        2 * |u 2| * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M₀ : Set _) := by
    rw [Measure.real, hvol_total, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Measure.real]
  linarith

private noncomputable def planarSquare (r : ℝ) (hr : 0 ≤ r) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := (WithLp.toLp 2) '' Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-r) r
  convex' := (convex_pi fun _ _ ↦ convex_Icc (-r) r).linear_image
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  isCompact' := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  nonempty' := ⟨0, 0, fun _ _ ↦ ⟨neg_nonpos.mpr hr, hr⟩, rfl⟩

private lemma isOriginSymmetric_planarSquare {r : ℝ} (hr : 0 ≤ r) :
    (planarSquare r hr).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨-x, fun i _ ↦ ?_, rfl⟩
  have hxi := hx i (Set.mem_univ i)
  change -(x i) ∈ Set.Icc (-r) r
  exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩

private lemma volume_real_planarSquare {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((planarSquare r hr : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set _) =
      (2 * r) ^ 2 := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-r) r) =
        ((planarSquare r hr : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    ext x
    simp only [Set.mem_preimage, MeasurableEquiv.coe_toLp_symm, planarSquare, ConvexBody.coe_mk,
      Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  have hvol :
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          ((planarSquare r hr : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set _) =
        (ENNReal.ofReal (2 * r)) ^ 2 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi, Real.volume_Icc]
    simp only [Finset.prod_const, Finset.card_fin]
    congr 2; ring
  rw [Measure.real, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

/-- **Sharpness of nonempty interior in $\mathbb{R}^3$**: there exist distinct origin-symmetric
convex bodies `K ≠ L` in `EuclideanSpace ℝ (Fin 3)` (the unit disk and centered square of area `π`
embedded in `ℝ² × {0}`) with identical hyperplane projection areas in every unit direction. -/
theorem exists_isOriginSymmetric_ne_of_projArea_eq_fin_three :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 3)),
      K.IsOriginSymmetric ∧ L.IsOriginSymmetric ∧
        (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → K.projArea u = L.projArea u) ∧ K ≠ L := by
  let r : ℝ := Real.sqrt Real.pi / 2
  have hr : 0 ≤ r := by positivity
  let M₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
  let N₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := planarSquare r hr
  let K : ConvexBody (EuclideanSpace ℝ (Fin 3)) := M₀.map embedTwoToThree.toContinuousLinearMap
  let L : ConvexBody (EuclideanSpace ℝ (Fin 3)) := N₀.map embedTwoToThree.toContinuousLinearMap
  have hM₀_symm : M₀.IsOriginSymmetric := by
    rw [isOriginSymmetric_iff]; intro x hx
    rw [mem_unitBall, norm_neg]; exact mem_unitBall.mp hx
  refine ⟨K, L, hM₀_symm.map _, (isOriginSymmetric_planarSquare hr).map _, ?_, ?_⟩
  · intro u hu
    rw [projArea_embedTwoToThree_map M₀ hu, projArea_embedTwoToThree_map N₀ hu]
    have hM₀ : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M₀ : Set _) = Real.pi := by
      rw [show (M₀ : Set (EuclideanSpace ℝ (Fin 2))) =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 by
        simp [M₀, unitBall_def, coe_closedBall],
        ← unitBallVol_eq_closedBall, unitBallVol_two]
    have hN₀ : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (N₀ : Set _) = Real.pi := by
      rw [volume_real_planarSquare hr]; dsimp only [r]
      rw [show 2 * (Real.sqrt Real.pi / 2) = Real.sqrt Real.pi by ring,
        Real.sq_sqrt Real.pi_pos.le]
    rw [hM₀, hN₀]
  · intro hKL
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hx₀_K : embedTwoToThree x₀ ∈ K := by
      rw [← SetLike.mem_coe, coe_map]
      exact ⟨x₀, by rw [SetLike.mem_coe, mem_unitBall, PiLp.norm_single, norm_one], rfl⟩
    have hx₀_L : embedTwoToThree x₀ ∈ L := by rwa [← hKL]
    rw [← SetLike.mem_coe, coe_map] at hx₀_L
    rcases hx₀_L with ⟨y₀, hyN, hyx⟩
    have hy_eq : y₀ = x₀ := embedTwoToThree.injective hyx
    subst hy_eq
    dsimp only [N₀, planarSquare, coe_mk] at hyN
    rcases hyN with ⟨z, hz, hzx⟩
    have h0 := congrFun (congrArg WithLp.ofLp hzx) (0 : Fin 2)
    have hz0 := (hz (0 : Fin 2) (Set.mem_univ _)).2
    have hx₀0 : x₀ (0 : Fin 2) = 1 := by simp [x₀]
    have hz0_eq : z 0 = 1 := h0.trans hx₀0
    have hle : (1 : ℝ) ≤ r := hz0_eq ▸ hz0
    have hsqrt : (2 : ℝ) ≤ Real.sqrt Real.pi := by dsimp only [r] at hle; linarith
    have hpi : (4 : ℝ) ≤ Real.pi := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.sqrt Real.pi) ^ 2 := by gcongr
        _ = Real.pi := Real.sq_sqrt Real.pi_pos.le
    linarith [Real.pi_lt_four]

end Witnesses

end ConvexBody
