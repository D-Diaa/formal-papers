module

public import PaperLib.MeasureTheory.Geometric.ConeAvoidance

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.ImageCone
import TauCeti.Geometry.Euclidean.Volume.Density
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Cone Containment and Coincidence of Approximate Tangent Planes

Approximate tangent plane cone containment, projection tilt bounds, Lipschitz-graph tangent
formulas, subset/intersection coincidence, and all-angle cone pinching on finite-dimensional
real inner product spaces:

1. **Isometry transport of approximate tangent planes**:
   preservation of `IsApproximateTangentPlaneAt` and `approxTangentPlane` under linear isometry
   equivalences (`MeasureTheory.isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff`,
   `MeasureTheory.approxTangentPlane_linearIsometryEquiv_image`).
2. **Unconditional `μHE[k]`-almost everywhere cone containment**:
   on any countably `k`-rectifiable subset `M ⊆ E` (without measurability or local finiteness),
   at `μHE[k]`-almost every `x ∈ M`, any local cone containment `M ∩ ball x r ⊆ closedCone x W s`
   forces `(P : Set E) ⊆ closedCone 0 W s` for every approximate tangent `k`-plane `P` of `M` at
   `x` (`MeasureTheory.ae_forall_subset_closedCone_of_isApproximateTangentPlaneAt`,
   `MeasureTheory.ae_subset_closedCone_of_isApproximateTangentPlaneAt`,
   `MeasureTheory.ae_subset_closedCone_approxTangentPlane`).
3. **Cone-avoidance tangent containment, tilt bounds, and subspace graphs**:
   combining Mattila's cone-avoidance rectifiability theorem with the equidimensional tilt bound
   yields `MeasureTheory.ae_approxTangentPlane_cone_avoiding` and
   `MeasureTheory.ae_approxTangentProjection_cone_avoiding`, alongside the explicit Kirszbraun
   graph tangent formula `MeasureTheory.ae_approxTangentPlane_subspaceGraph`.
4. **Subset propagation, intersection coincidence, and all-angle pinching**:
   propagation of `approxTangentPlane` from subsets to supersets, `μHE[k]`-almost everywhere
   agreement on intersections of rectifiable sets, and subspace identification from all-angle
   local cone pinching (`MeasureTheory.ae_isApproximateTangentPlaneAt_of_subset`,
   `MeasureTheory.ae_approxTangentPlane_eq_of_subset`,
   `MeasureTheory.ae_approxTangentPlane_inter_eq`,
   `MeasureTheory.ae_eq_of_forall_subset_closedCone`).

## Main declarations

- `MeasureTheory.isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff`,
  `MeasureTheory.approxTangentPlane_linearIsometryEquiv_image`
- `MeasureTheory.ae_forall_subset_closedCone_of_isApproximateTangentPlaneAt`,
  `MeasureTheory.ae_subset_closedCone_of_isApproximateTangentPlaneAt`,
  `MeasureTheory.ae_subset_closedCone_approxTangentPlane`
- `MeasureTheory.ae_approxTangentPlane_cone_avoiding`,
  `MeasureTheory.ae_approxTangentProjection_cone_avoiding`,
  `MeasureTheory.ae_approxTangentPlane_subspaceGraph`
- `MeasureTheory.ae_isApproximateTangentPlaneAt_of_subset`,
  `MeasureTheory.ae_approxTangentPlane_eq_of_subset`,
  `MeasureTheory.ae_approxTangentPlane_inter_eq`,
  `MeasureTheory.ae_eq_of_forall_subset_closedCone`
-/

public section

open Filter Function Metric Module Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace MeasureTheory

section ApproximateTangentContainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear isometry equivalences preserve `IsApproximateTangentPlaneAt`. -/
theorem isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E} :
    IsApproximateTangentPlaneAt k (e '' M) (e x) (P.map e.toLinearMap) ↔
      IsApproximateTangentPlaneAt k M x P := by
  rw [isApproximateTangentPlaneAt_iff, isApproximateTangentPlaneAt_iff]
  have hdim : Module.finrank ℝ (P.map e.toLinearMap) = Module.finrank ℝ P :=
    (e.toLinearEquiv.submoduleMap P).finrank_eq.symm
  have hball (r : ℝ) : (e '' M) ∩ closedBall (e x) r = e '' (M ∩ closedBall x r) := by
    ext y; constructor
    · rintro ⟨⟨z, hzM, rfl⟩, hzB⟩
      exact ⟨z, ⟨hzM, by simpa [mem_closedBall, e.isometry.dist_eq] using hzB⟩, rfl⟩
    · rintro ⟨z, ⟨hzM, hzB⟩, rfl⟩
      exact ⟨⟨z, hzM, rfl⟩, by simpa [mem_closedBall, e.isometry.dist_eq] using hzB⟩
  have hPmap : ((P.map e.toLinearMap : Submodule ℝ F) : Set F) = e '' (P : Set E) := by
    ext z; simp
  have hcone (ε r : ℝ) :
      {z ∈ (e '' M) ∩ closedBall (e x) r |
        ε * dist z (e x) <
          infDist (z - e x) ((P.map e.toLinearMap : Submodule ℝ F) : Set F)} =
      e '' {y ∈ M ∩ closedBall x r | ε * dist y x < infDist (y - x) (P : Set E)} := by
    ext z; constructor
    · rintro ⟨⟨⟨y, hyM, rfl⟩, hyB⟩, hlt⟩
      refine ⟨y, ⟨⟨hyM, by simpa [mem_closedBall, e.isometry.dist_eq] using hyB⟩, ?_⟩, rfl⟩
      rwa [e.isometry.dist_eq, ← map_sub, hPmap, infDist_image e.isometry] at hlt
    · rintro ⟨y, ⟨⟨hyM, hyB⟩, hlt⟩, rfl⟩
      refine ⟨⟨⟨y, hyM, rfl⟩, by simpa [mem_closedBall, e.isometry.dist_eq] using hyB⟩, ?_⟩
      rwa [e.isometry.dist_eq, ← map_sub, hPmap, infDist_image e.isometry]
  have hmu1 (r : ℝ) :
      μHE[k] ((e '' M) ∩ closedBall (e x) r) = μHE[k] (M ∩ closedBall x r) := by
    rw [hball, e.isometry.euclideanHausdorffMeasure_image]
  have hmu2 (ε r : ℝ) :
      μHE[k] {z ∈ (e '' M) ∩ closedBall (e x) r |
        ε * dist z (e x) <
          infDist (z - e x) ((P.map e.toLinearMap : Submodule ℝ F) : Set F)} =
      μHE[k] {y ∈ M ∩ closedBall x r | ε * dist y x < infDist (y - x) (P : Set E)} := by
    rw [hcone, e.isometry.euclideanHausdorffMeasure_image]
  simp only [hdim, hmu1, hmu2]

/-- Linear isometry equivalences transport the canonical approximate tangent plane
`approxTangentPlane`. -/
theorem approxTangentPlane_linearIsometryEquiv_image
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) (M : Set E) (x : E) :
    (approxTangentPlane k M x).map e.toLinearMap = approxTangentPlane k (e '' M) (e x) := by
  have himg : e.symm '' (e '' M) = M := by
    ext z
    simp only [mem_image, LinearIsometryEquiv.symm_apply_apply, exists_exists_and_eq_and,
      exists_eq_right]
  have he_inv (Q : Submodule ℝ F) : ((Q.map e.symm.toLinearMap).map e.toLinearMap) = Q := by
    ext z; simp
  by_cases h : ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P
  · obtain ⟨P, hP, huniq⟩ := h
    have hP_img := (isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff e).mpr hP
    have huniq_img :
        ∀ Q, IsApproximateTangentPlaneAt k (e '' M) (e x) Q → Q = P.map e.toLinearMap := by
      intro Q hQ
      have hQ' := (isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff e.symm).mpr hQ
      rw [himg, e.symm_apply_apply] at hQ'
      calc Q = (Q.map e.symm.toLinearMap).map e.toLinearMap := (he_inv Q).symm
        _ = P.map e.toLinearMap := by rw [huniq _ hQ']
    rw [approxTangentPlane_eq_of_unique hP huniq,
      approxTangentPlane_eq_of_unique hP_img huniq_img]
  · have h' : ¬ ∃! Q : Submodule ℝ F, IsApproximateTangentPlaneAt k (e '' M) (e x) Q := by
      rintro ⟨Q, hQ, huniqQ⟩
      refine h ⟨Q.map e.symm.toLinearMap, ?_, fun P hP ↦ ?_⟩
      · have hQ' := (isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff e.symm).mpr hQ
        rwa [himg, e.symm_apply_apply] at hQ'
      · have heq := huniqQ (P.map e.toLinearMap)
          ((isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff e).mpr hP)
        ext z; constructor
        · intro hz; exact ⟨e z, heq ▸ Submodule.mem_map_of_mem hz, e.symm_apply_apply z⟩
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp (heq.symm ▸ hw)
          simpa [← huw] using hu
    rw [approxTangentPlane_eq_bot_of_not_existsUnique h,
      approxTangentPlane_eq_bot_of_not_existsUnique h', Submodule.map_bot]

omit [FiniteDimensional ℝ E] in
private lemma range_fderivWithin_subset_closedCone_of_offCenter_density_one
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    {A : Set U} {f : U → E} {u₀ : U} (hu₀ : u₀ ∈ A)
    (hdens : ∀ (m : ℕ) (w : ℝ → U) (δ : ℝ → ℝ), Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (A ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))
    {D : U →L[ℝ] E} (hdiff : HasFDerivWithinAt f D A u₀)
    {W : Submodule ℝ E} {s r : ℝ} (hr : 0 < r)
    (hcone : f '' A ∩ Metric.ball (f u₀) r ⊆ closedCone (f u₀) W s) :
    (LinearMap.range D.toLinearMap : Set E) ⊆ closedCone 0 W s := by
  refine subset_closedCone_of_tangentConeAt ?_ hr hcone
  rintro _ ⟨v, rfl⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [map_zero]; exact zero_mem_tangentConeAt (subset_closure ⟨u₀, hu₀, rfl⟩)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hseq (n : ℕ) : ∃ u ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / ((n : ℝ) + 1) ∧
      u ∈ closedBall (u₀ + ρ • v) ((1 / ((n : ℝ) + 1)) * ‖v‖ * ρ) := by
    let δ (ρ : ℝ) : ℝ := (1 / ((n : ℝ) + 1)) * ‖v‖ * ρ
    let w (ρ : ℝ) : U := u₀ + ρ • v
    have hδ_tend : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := tendsto_iff_comap.mpr
      (comap_mulLeft_nhdsGT_zero (by positivity : 0 < (1 / ((n : ℝ) + 1)) * ‖v‖)).ge
    have hmem :
        ∀ᶠ ρ in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w ρ) (((n + 1 : ℕ) : ℝ) * δ ρ) := by
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      rw [mem_closedBall, dist_eq_norm, show u₀ - w ρ = -(ρ • v) by dsimp [w]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hρ.le,
        show ((n + 1 : ℕ) : ℝ) * ((1 / ((n : ℝ) + 1)) * ‖v‖ * ρ) = ρ * ‖v‖ by
          push_cast; field_simp]
    have hpos_ev := (hdens (n + 1) w δ hδ_tend hmem).eventually (lt_mem_nhds zero_lt_one)
    obtain ⟨ρ, hρ_ratio, hρ_pos, hρ_lt⟩ :=
      (hpos_ev.and (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).exists
    have hmeas_pos : 0 < volume (A ∩ closedBall (w ρ) (δ ρ)) := by
      by_contra hle
      have h0 : volume (A ∩ closedBall (w ρ) (δ ρ)) = 0 :=
        le_antisymm (not_lt.mp hle) zero_le
      rw [h0, ENNReal.zero_div] at hρ_ratio; exact lt_irrefl _ hρ_ratio
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hmeas_pos.ne'
    exact ⟨u, hu.1, ρ, hρ_pos, hρ_lt, hu.2⟩
  choose u huA ρ hρ_pos hρ_lt hu_ball using hseq
  have hu_dist (n : ℕ) : dist (u n) u₀ ≤ 2 * ‖v‖ * ρ n := by
    have h1 := mem_closedBall.mp (hu_ball n)
    have h2 : dist (u₀ + ρ n • v) u₀ = ρ n * ‖v‖ := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (hρ_pos n).le]
    have hinv_le : (1 / ((n : ℝ) + 1) : ℝ) ≤ 1 := by
      rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    calc dist (u n) u₀
        ≤ dist (u n) (u₀ + ρ n • v) + dist (u₀ + ρ n • v) u₀ := dist_triangle _ _ _
      _ ≤ (1 / ((n : ℝ) + 1)) * ‖v‖ * ρ n + ρ n * ‖v‖ := add_le_add h1 h2.le
      _ ≤ 1 * ‖v‖ * ρ n + ρ n * ‖v‖ := by have hpn := (hρ_pos n).le; gcongr
      _ = 2 * ‖v‖ * ρ n := by ring
  have hρ_tend : Tendsto ρ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (hρ_pos n).le) (fun n ↦ (hρ_lt n).le)
  have hu_tend : Tendsto u atTop (𝓝 u₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hρ_tend.const_mul (2 * ‖v‖)) (fun _ ↦ dist_nonneg) hu_dist
  have hd_tend : Tendsto (fun n ↦ f (u n) - f u₀) atTop (𝓝 0) := by
    simpa using (hdiff.continuousWithinAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall huA⟩)).sub
        (tendsto_const_nhds (x := f u₀))
  have hsec_tend : Tendsto (fun n ↦ (ρ n)⁻¹ • (f (u n) - f u₀)) atTop (𝓝 (D v)) := by
    have hrem :
        Tendsto (fun n ↦ (ρ n)⁻¹ • (f (u n) - f u₀ - D (u n - u₀))) atTop (𝓝 0) := by
      rw [NormedAddCommGroup.tendsto_atTop]; intro ε hε
      have ho :=
        hdiff.isLittleO.bound (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hv_pos))
      obtain ⟨δ₁, hδ₁, hball⟩ :=
        Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp ho)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_tend (Metric.ball_mem_nhds u₀ hδ₁))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hbn := hball (u n) (hN n hn) (huA n)
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos n).le)]
      have hle := mul_le_mul_of_nonneg_left (hbn.trans (mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using hu_dist n) (by positivity)))
        (inv_nonneg.mpr (hρ_pos n).le)
      have heq : (ρ n)⁻¹ * ((ε / (4 * ‖v‖)) * (2 * ‖v‖ * ρ n)) = ε / 2 := by
        have h1 : ρ n ≠ 0 := (hρ_pos n).ne'; have h2 : ‖v‖ ≠ 0 := hv_pos.ne'
        field_simp [h1, h2]; ring
      linarith
    have harg_tend : Tendsto (fun n ↦ (ρ n)⁻¹ • (u n - u₀)) atTop (𝓝 v) := by
      rw [NormedAddCommGroup.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hv_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub_eq : (ρ n)⁻¹ • (u n - u₀) - v = (ρ n)⁻¹ • (u n - (u₀ + ρ n • v)) := by
        rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hρ_pos n).ne',
          one_smul]
        abel
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos n).le)]
      have h1 : ‖u n - (u₀ + ρ n • v)‖ ≤ (1 / ((n : ℝ) + 1)) * ‖v‖ * ρ n := by
        simpa [dist_eq_norm] using mem_closedBall.mp (hu_ball n)
      have h2 :
          (ρ n)⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖v‖ * ρ n) = (1 / ((n : ℝ) + 1)) * ‖v‖ := by
        have hr : ρ n ≠ 0 := (hρ_pos n).ne'; field_simp [hr]
      have h3 : (1 / ((n : ℝ) + 1) : ℝ) < ε / ‖v‖ := lt_of_le_of_lt (by gcongr) hN
      calc (ρ n)⁻¹ * ‖u n - (u₀ + ρ n • v)‖
          ≤ (ρ n)⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖v‖ * ρ n) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hρ_pos n).le)
        _ = (1 / ((n : ℝ) + 1)) * ‖v‖ := h2
        _ < (ε / ‖v‖) * ‖v‖ := mul_lt_mul_of_pos_right h3 hv_pos
        _ = ε := div_mul_cancel₀ _ hv_pos.ne'
    have hsum : (fun n ↦ (ρ n)⁻¹ • (f (u n) - f u₀)) =
        fun n ↦ (ρ n)⁻¹ • (f (u n) - f u₀ - D (u n - u₀)) + D ((ρ n)⁻¹ • (u n - u₀)) := by
      ext n; rw [D.map_smul, ← smul_add, sub_add_cancel]
    rw [hsum]; simpa using hrem.add ((D.continuous.tendsto v).comp harg_tend)
  exact mem_tangentConeAt_of_seq atTop (fun n ↦ (ρ n)⁻¹) (fun n ↦ f (u n) - f u₀) hd_tend
    (Eventually.of_forall fun n ↦ ⟨u n, huA n, by simp⟩) hsec_tend

/-- **Unconditional `μHE[k]`-almost everywhere cone containment of approximate tangent planes**:
for any countably `k`-rectifiable subset `M ⊆ E` (without measurability or local finiteness),
outside a single `μHE[k]`-null set, every point `x ∈ M` where
`M ∩ Metric.ball x r ⊆ closedCone x W s` for some `r > 0`, subspace `W`, and angle `s` satisfies
`(P : Set E) ⊆ closedCone 0 W s` for every approximate tangent `k`-plane `P` of `M` at `x`. -/
theorem ae_forall_subset_closedCone_of_isApproximateTangentPlaneAt
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) :
    ∀ᵐ x ∂μHE[k], x ∈ M →
      ∀ (W : Submodule ℝ E) (s r : ℝ), 0 < r →
        M ∩ Metric.ball x r ⊆ closedCone x W s →
        ∀ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P →
          (P : Set E) ⊆ closedCone 0 W s := by
  obtain ⟨A, f, _, hbi, hcover⟩ := hM.exists_bilipschitz_cover
  choose K L hLip hAnti using hbi
  let B (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := A n ∩ f n ⁻¹' M
  let S (n : ℕ) : Set E := f n '' B n
  have hAntiB (n : ℕ) : AntilipschitzWith (L n) ((B n).domRestrict (f n)) := fun x y ↦
    hAnti n ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
  have hSM (n : ℕ) : S n ⊆ M := by rintro _ ⟨_, hu, rfl⟩; exact hu.2
  have hS_rec (n : ℕ) : TauCeti.CountablyRectifiable k (S n) :=
    TauCeti.CountablyRectifiable.of_lipschitzOnWith (hLip n).lipschitzOnWith
  have hcovB : μHE[k] (M \ ⋃ n, S n) = 0 := by
    refine measure_mono_null ?_ hcover; rintro y ⟨hyM, hy⟩; refine ⟨hyM, fun h ↦ hy ?_⟩
    obtain ⟨n, u, huA, rfl⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨n, u, ⟨huA, hyM⟩, rfl⟩
  have hpatch (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ S n →
      ∀ (W : Submodule ℝ E) (s r : ℝ), 0 < r → M ∩ Metric.ball x r ⊆ closedCone x W s →
        ∀ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P →
          (P : Set E) ⊆ closedCone 0 W s := by
    let D₁ := {u | ¬ (u ∈ B n → ∀ (m : ℕ) (w : ℝ → EuclideanSpace ℝ (Fin k)) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (B n ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))}
    let R := {u | DifferentiableAt ℝ (f n) u ∧ (fderiv ℝ (f n) u).normDet ≠ 0}
    have hD₁_vol : volume D₁ = 0 := ae_iff.mp (ae_offCenter_density_one (B n))
    have hD₁_img : μHE[k] (f n '' D₁) = 0 := by
      have hle :=
        (LipschitzWith.lipschitzOnWith (hLip n) (s := D₁)).euclideanHausdorffMeasure_image_le k
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hD₁_vol, mul_zero,
        nonpos_iff_eq_zero] at hle
    have hR_img : μHE[k] (f n '' Rᶜ) = 0 := by
      simpa only [finrank_euclideanSpace_fin] using
        LipschitzWith.euclideanHausdorffMeasure_image_compl_setOf_regular (hLip n)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_union_null hD₁_img hR_img),
      (hS_rec n).ae_unique_isApproximateTangentPlaneAt] with x hx_good huniq hxS
    obtain ⟨u, huB, rfl⟩ := hxS
    have huD : u ∉ D₁ := fun h ↦ hx_good (Or.inl ⟨u, h, rfl⟩)
    have huR : u ∈ R := by_contra fun h ↦ hx_good (Or.inr ⟨u, h, rfl⟩)
    have hdens := (not_not.mp huD) huB
    have hinj : Function.Injective (fderiv ℝ (f n) u) :=
      ((fderiv ℝ (f n) u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp huR.2
    let P₀ : Submodule ℝ E := LinearMap.range (fderiv ℝ (f n) u).toLinearMap
    have hP₀_tan : IsApproximateTangentPlaneAt k (S n) (f n u) P₀ := by
      have hdim₀ : Module.finrank ℝ P₀ = k := by
        simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hinj
      refine isApproximateTangentPlaneAt_iff.mpr ⟨hdim₀, ?_, fun ε hε ↦ ?_⟩
      · have hd₀ : Tendsto (fun r ↦ μHE[k] (B n ∩ closedBall u r) /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 1) :=
          (hdens 0 (fun _ ↦ u) id tendsto_id (Eventually.of_forall fun _ ↦ by simp)).congr
            fun r ↦ by
              dsimp only [id_eq]
              rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
                Measure.addHaar_closedBall_center volume u r]
        have hliminf :=
          ((LipschitzWith.lipschitzOnWith (hLip n)).weaken (le_max_left (K n) 1)
            |>.le_liminf_euclideanHausdorffMeasure_image_inter_closedBall_div
              (fun x y ↦ (hAntiB n x y).trans (by gcongr; exact le_max_left _ _))
              (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
              (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) huB hd₀)
        exact ((ENNReal.inv_pos.mpr
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)).trans_le hliminf).trans_le liminf_le_limsup
      · obtain ⟨r₀, hr₀, hcone⟩ :=
          huR.1.hasFDerivAt.hasFDerivWithinAt.exists_pos_forall_infDist_range_le huB (hAntiB n) hε
        refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
        filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hr⟩
        have hempty : {z ∈ S n ∩ closedBall (f n u) r |
            ε * dist z (f n u) < infDist (z - f n u) (P₀ : Set E)} = ∅ :=
          eq_empty_of_forall_notMem fun z ⟨⟨hzS, hzB⟩, hlt⟩ ↦
            not_lt_of_ge (hcone z hzS ((mem_closedBall.mp hzB).trans_lt hr)) hlt
        change μHE[k] _ / _ = 0
        rw [hempty, measure_empty, ENNReal.zero_div]
    intro W s r hr hM_cone P hP
    have hP_Sn : IsApproximateTangentPlaneAt k (S n) (f n u) P := by
      rw [isApproximateTangentPlaneAt_iff] at hP ⊢
      refine ⟨hP.1, (isApproximateTangentPlaneAt_iff.mp hP₀_tan).2.1, fun ε hε ↦ ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hP.2.2 ε hε)
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun ρ ↦ ?_)
      have hsub_set : {z ∈ S n ∩ closedBall (f n u) ρ |
          ε * dist z (f n u) < infDist (z - f n u) (P : Set E)} ⊆
          {z ∈ M ∩ closedBall (f n u) ρ |
            ε * dist z (f n u) < infDist (z - f n u) (P : Set E)} :=
        fun z ⟨⟨hzS, hzB⟩, hlt⟩ ↦ ⟨⟨hSM n hzS, hzB⟩, hlt⟩
      exact ENNReal.div_le_div_right (measure_mono hsub_set) _
    rw [huniq ⟨u, huB, rfl⟩ P P₀ hP_Sn hP₀_tan]
    exact range_fderivWithin_subset_closedCone_of_offCenter_density_one huB hdens
      huR.1.hasFDerivAt.hasFDerivWithinAt hr (fun z ⟨hzS, hzB⟩ ↦ hM_cone ⟨hSM n hzS, hzB⟩)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcovB,
    ae_all_iff.mpr hpatch] with x hcov hx hxM
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (not_not.mp fun h ↦ hcov ⟨hxM, h⟩)
  exact hx n hxn

/-- Fixed-cone specialization of
`ae_forall_subset_closedCone_of_isApproximateTangentPlaneAt`. -/
theorem ae_subset_closedCone_of_isApproximateTangentPlaneAt
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) (W : Submodule ℝ E) (s : ℝ) :
    ∀ᵐ x ∂μHE[k], x ∈ M → (∃ r > 0, M ∩ Metric.ball x r ⊆ closedCone x W s) →
      ∀ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P →
        (P : Set E) ⊆ closedCone 0 W s := by
  filter_upwards [ae_forall_subset_closedCone_of_isApproximateTangentPlaneAt hM] with x hx
    hxM ⟨r, hr, hsub⟩ P hP
  exact hx hxM W s r hr hsub P hP

/-- Canonical approximate tangent plane containment for null-measurable countably `k`-rectifiable
sets with locally finite `μHE[k]` measure. -/
theorem ae_subset_closedCone_approxTangentPlane
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) (W : Submodule ℝ E) (s : ℝ) :
    ∀ᵐ x ∂μHE[k], x ∈ M → (∃ r > 0, M ∩ Metric.ball x r ⊆ closedCone x W s) →
      IsApproximateTangentPlaneAt k M x (approxTangentPlane k M x) ∧
        ((approxTangentPlane k M x : Set E) ⊆ closedCone 0 W s) := by
  filter_upwards [hM.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm,
    ae_subset_closedCone_of_isApproximateTangentPlaneAt hM W s] with x htan hsub hxM hcone
  exact ⟨(htan hxM).1, hsub hxM hcone _ (htan hxM).1⟩

/-- **Cone-avoidance approximate tangent plane containment and tilt bound**: if `S ⊆ E` satisfies
local cone avoidance around a `k`-dimensional subspace `W` at angle `s ∈ [0, π / 2)`, then
`μHE[k]`-almost every `x ∈ S` satisfies `(P : Set E) ⊆ closedCone 0 W s`,
`(W : Set E) ⊆ closedCone 0 P s`, and `‖P.starProjection - W.starProjection‖ ≤ Real.sin s`
for every approximate tangent `k`-plane `P` of `S` at `x`. -/
theorem ae_approxTangentPlane_cone_avoiding [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (W : Submodule ℝ E) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x W s) :
    ∀ᵐ x ∂μHE[Module.finrank ℝ W], x ∈ S →
      ∀ P : Submodule ℝ E, IsApproximateTangentPlaneAt (Module.finrank ℝ W) S x P →
        (P : Set E) ⊆ closedCone 0 W s ∧ (W : Set E) ⊆ closedCone 0 P s ∧
          ‖P.starProjection - W.starProjection‖ ≤ Real.sin s := by
  have hS_rec := countablyRectifiable_of_local_cone_avoidance S W hs0 hs hS
  filter_upwards [ae_subset_closedCone_of_isApproximateTangentPlaneAt hS_rec W s] with x hx
    hxS P hP
  have hsub := hx hxS (hS x hxS) P hP
  have hdim : Module.finrank ℝ P = Module.finrank ℝ W := (isApproximateTangentPlaneAt_iff.mp hP).1
  exact ⟨hsub, subset_closedCone_symm_of_finrank_eq hdim hs0 hs hsub,
    norm_starProjection_sub_le_of_subset_closedCone hdim hs0 hs hsub⟩

/-- Canonical `approxTangentPlane` and `approxTangentProjection` version of
`ae_approxTangentPlane_cone_avoiding` when `S` is null-measurable with locally finite `μHE[k]`
measure. -/
theorem ae_approxTangentProjection_cone_avoiding [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (W : Submodule ℝ E) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hSm : NullMeasurableSet S μHE[Module.finrank ℝ W])
    [IsLocallyFiniteMeasure (μHE[Module.finrank ℝ W].restrict S)]
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x W s) :
    ∀ᵐ x ∂μHE[Module.finrank ℝ W], x ∈ S →
      IsApproximateTangentPlaneAt (Module.finrank ℝ W) S x
          (approxTangentPlane (Module.finrank ℝ W) S x) ∧
        ((approxTangentPlane (Module.finrank ℝ W) S x : Set E) ⊆ closedCone 0 W s) ∧
        ((W : Set E) ⊆ closedCone 0 (approxTangentPlane (Module.finrank ℝ W) S x) s) ∧
        ‖approxTangentProjection (Module.finrank ℝ W) S x - W.starProjection‖ ≤
          Real.sin s := by
  have hS_rec := countablyRectifiable_of_local_cone_avoidance S W hs0 hs hS
  filter_upwards [hS_rec.ae_isApproximateTangentPlaneAt_approxTangentPlane hSm,
    ae_approxTangentPlane_cone_avoiding S W hs0 hs hS] with x htan hcone hxS
  obtain ⟨h1, h2, h3⟩ := hcone hxS _ (htan hxS).1
  exact ⟨(htan hxS).1, h1, h2, by simpa [approxTangentProjection_def] using h3⟩

/-- **Approximate tangent plane of a subspace Lipschitz graph**: for `Φ : V → Vᗮ` that is
`K`-Lipschitz on `A ⊆ V`, there exists a globally `K`-Lipschitz Kirszbraun extension `Φ' : V → Vᗮ`
agreeing with `Φ` on `A` such that at Lebesgue-almost every `v ∈ A`,
`subspaceGraphLinearSubspace (fderiv ℝ Φ' v)` is the unique approximate tangent
`(finrank ℝ V)`-plane of `subspaceGraph Φ A` at `(v : E) + (Φ v : E)`. Whenever `0 ≤ s < π / 2`
and `(K : ℝ) ≤ Real.tan s`, this tangent plane lies in `closedCone 0 V s` and its projection lies
within `Real.sin s` of `V.starProjection`. -/
theorem ae_approxTangentPlane_subspaceGraph [MeasurableSpace E] [BorelSpace E]
    {V : Submodule ℝ E} {Φ : V → Vᗮ} {A : Set V} {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ A) :
    ∃ Φ' : V → Vᗮ, LipschitzWith K Φ' ∧ EqOn Φ' Φ A ∧
      ∀ᵐ v ∂volume, v ∈ A →
        let P := subspaceGraphLinearSubspace (fderiv ℝ Φ' v)
        IsApproximateTangentPlaneAt (Module.finrank ℝ V) (subspaceGraph Φ A)
            ((v : E) + (Φ v : E)) P ∧
          (∀ Q, IsApproximateTangentPlaneAt (Module.finrank ℝ V) (subspaceGraph Φ A)
            ((v : E) + (Φ v : E)) Q → Q = P) ∧
          approxTangentPlane (Module.finrank ℝ V) (subspaceGraph Φ A)
            ((v : E) + (Φ v : E)) = P ∧
          ∀ {s : ℝ}, 0 ≤ s → s < Real.pi / 2 → (K : ℝ) ≤ Real.tan s →
            (P : Set E) ⊆ closedCone 0 V s ∧
              ‖P.starProjection - V.starProjection‖ ≤ Real.sin s := by
  obtain ⟨Φ', hΦ', hEq⟩ := hΦ.exists_kirszbraun_extension
  refine ⟨Φ', hΦ', hEq, ?_⟩
  filter_upwards [ae_approxTangentPlane_lipschitzGraph hΦ hΦ' hEq] with v hv hvA
  obtain ⟨hTan, hUniq, _⟩ := hv hvA
  let e := V.orthogonalDecomposition.symm
  have hx_eq : e (WithLp.toLp 2 (v, Φ v)) = (v : E) + (Φ v : E) := by simp [e]
  have himg : e.symm '' subspaceGraph Φ A = lipschitzGraph Φ A := by
    simpa [e] using orthogonalDecomposition_image_subspaceGraph Φ A
  have hTan_E : IsApproximateTangentPlaneAt (Module.finrank ℝ V) (subspaceGraph Φ A)
      ((v : E) + (Φ v : E)) (subspaceGraphLinearSubspace (fderiv ℝ Φ' v)) := by
    rw [← subspaceGraph_eq_image_lipschitzGraph, ← hx_eq, subspaceGraphLinearSubspace_def]
    exact (isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff e).mpr hTan
  have hUniq_E : ∀ Q, IsApproximateTangentPlaneAt (Module.finrank ℝ V) (subspaceGraph Φ A)
      ((v : E) + (Φ v : E)) Q → Q = subspaceGraphLinearSubspace (fderiv ℝ Φ' v) := by
    intro Q hQ
    have hQ' := (isApproximateTangentPlaneAt_linearIsometryEquiv_image_iff e.symm).mpr hQ
    rw [himg, ← hx_eq, e.symm_apply_apply] at hQ'
    calc Q = (Q.map e.symm.toLinearMap).map e.toLinearMap := by ext z; simp
      _ = subspaceGraphLinearSubspace (fderiv ℝ Φ' v) := by
          rw [hUniq _ hQ', subspaceGraphLinearSubspace_def]
  refine ⟨hTan_E, hUniq_E, approxTangentPlane_eq_of_unique hTan_E hUniq_E, fun {s} hs0 hs hK ↦ ?_⟩
  have hP_sub :
      (subspaceGraphLinearSubspace (fderiv ℝ Φ' v) : Set E) ⊆ closedCone 0 V s := by
    intro x hx
    rw [SetLike.mem_coe, mem_subspaceGraphLinearSubspace_iff] at hx
    rw [mem_closedCone_iff_norm_starProjection_le_tan hs0 hs, sub_zero, V.starProjection_apply,
      Vᗮ.starProjection_apply, Submodule.norm_coe, Submodule.norm_coe, hx]
    exact ((fderiv ℝ Φ' v).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hΦ') (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))
  exact ⟨hP_sub, norm_starProjection_sub_le_of_subset_closedCone
    (isApproximateTangentPlaneAt_iff.mp hTan_E).1 hs0 hs hP_sub⟩

/-- **Subset tangent propagation**: if `S ⊆ M`, `S` is countably `k`-rectifiable, both `S` and `M`
are `μHE[k]`-null-measurable, and `μHE[k].restrict M` is locally finite, then for `μHE[k]`-almost
every `x ∈ S`, `approxTangentPlane k S x` is an approximate tangent `k`-plane of `M` at `x`. -/
theorem ae_isApproximateTangentPlaneAt_of_subset [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {S M : Set E} (hSM : S ⊆ M) (hS : TauCeti.CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (hMm : NullMeasurableSet M μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] :
    ∀ᵐ x ∂μHE[k], x ∈ S → IsApproximateTangentPlaneAt k M x (approxTangentPlane k S x) := by
  have : IsLocallyFiniteMeasure (μHE[k].restrict S) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono hSM le_rfl)
  have : IsLocallyFiniteMeasure (μHE[k].restrict (M \ S)) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono sdiff_subset le_rfl)
  have hzero :=
    TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
      k (hMm.diff hSm)
  filter_upwards [hS.ae_isApproximateTangentPlaneAt_approxTangentPlane hSm, hzero] with x hS_tan
    hx_zero hxS
  have hP := (hS_tan hxS).1
  rw [isApproximateTangentPlaneAt_iff] at hP ⊢
  refine ⟨hP.1,
    lt_of_lt_of_le hP.2.1 (limsup_le_limsup (Eventually.of_forall fun r ↦ by gcongr)),
    fun ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hP.2.2 ε hε).add (hx_zero fun h ↦ h.2 hxS))
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ((measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)) _
  by_cases hzS : z ∈ S
  · exact Or.inl ⟨⟨hzS, hz.1.2⟩, hz.2⟩
  · exact Or.inr ⟨⟨hz.1.1, hzS⟩, hz.1.2⟩

/-- **Subset tangent coincidence**: if `S ⊆ M`, `M` is countably `k`-rectifiable, both `S` and `M`
are `μHE[k]`-null-measurable, and `μHE[k].restrict M` is locally finite, then
`approxTangentPlane k S x = approxTangentPlane k M x` for `μHE[k]`-almost every `x ∈ S`. -/
theorem ae_approxTangentPlane_eq_of_subset [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {S M : Set E} (hSM : S ⊆ M) (hM : TauCeti.CountablyRectifiable k M)
    (hSm : NullMeasurableSet S μHE[k]) (hMm : NullMeasurableSet M μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] :
    ∀ᵐ x ∂μHE[k], x ∈ S → approxTangentPlane k S x = approxTangentPlane k M x := by
  have hS : TauCeti.CountablyRectifiable k S := hM.mono hSM
  filter_upwards [ae_isApproximateTangentPlaneAt_of_subset hSM hS hSm hMm,
    hM.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm] with x hxS hxM hmem
  exact (hxM (hSM hmem)).2 (approxTangentPlane k S x) (hxS hmem)

/-- **Intersection tangent coincidence**: for any two `μHE[k]`-null-measurable, countably
`k`-rectifiable sets `S₁, S₂` with locally finite `μHE[k]` measures, `approxTangentPlane k S₁ x =
approxTangentPlane k S₂ x` for `μHE[k]`-almost every `x ∈ S₁ ∩ S₂`. -/
theorem ae_approxTangentPlane_inter_eq [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {S₁ S₂ : Set E}
    (hS₁ : TauCeti.CountablyRectifiable k S₁) (hS₂ : TauCeti.CountablyRectifiable k S₂)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂m : NullMeasurableSet S₂ μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict S₁)]
    [IsLocallyFiniteMeasure (μHE[k].restrict S₂)] :
    ∀ᵐ x ∂μHE[k], x ∈ S₁ ∩ S₂ → approxTangentPlane k S₁ x = approxTangentPlane k S₂ x := by
  have h1 := ae_approxTangentPlane_eq_of_subset inter_subset_left hS₁ (hS₁m.inter hS₂m) hS₁m
  have h2 := ae_approxTangentPlane_eq_of_subset inter_subset_right hS₂ (hS₁m.inter hS₂m) hS₂m
  filter_upwards [h1, h2] with x hx1 hx2 hx
  exact (hx1 hx).symm.trans (hx2 hx)

/-- **All-angle cone pinching yields subspace coincidence**: on a countably `k`-rectifiable set
`M ⊆ E`, at `μHE[k]`-almost every `x ∈ M`, if `M` lies locally in `closedCone x W s` for every
`s > 0` where `Module.finrank ℝ W = k`, then every approximate tangent `k`-plane of `M` at `x`
equals `W`. -/
theorem ae_eq_of_forall_subset_closedCone [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {M : Set E} (hM : TauCeti.CountablyRectifiable k M) (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) :
    ∀ᵐ x ∂μHE[k], x ∈ M →
      (∀ s > 0, ∃ r > 0, M ∩ Metric.ball x r ⊆ closedCone x W s) →
      ∀ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P → P = W := by
  filter_upwards [ae_forall_subset_closedCone_of_isApproximateTangentPlaneAt hM] with x hx
    hxM hall P hP
  have hP_dim : Module.finrank ℝ P = Module.finrank ℝ W :=
    (isApproximateTangentPlaneAt_iff.mp hP).1.trans hW.symm
  have hnorm_le : ‖P.starProjection - W.starProjection‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let s : ℝ := min (Real.pi / 4) (ε / 2)
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have hs_lt : s < Real.pi / 2 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
    obtain ⟨r, hr, hcone⟩ := hall s hs0
    have hsub := hx hxM W s r hr hcone P hP
    exact (norm_starProjection_sub_le_of_subset_closedCone hP_dim hs0.le hs_lt hsub).trans
      ((Real.sin_le hs0.le).trans ((min_le_right _ _).trans (by linarith)))
  have hproj_eq : P.starProjection = W.starProjection :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm_le)
  rw [← P.range_starProjection, ← W.range_starProjection, hproj_eq]

end ApproximateTangentContainment

end MeasureTheory
