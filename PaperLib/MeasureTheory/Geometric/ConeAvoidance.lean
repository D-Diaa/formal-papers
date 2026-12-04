module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
public import PaperLib.MeasureTheory.Geometric.SubspaceCone
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Grassmannian Projection Nets, Equidimensional Cone Tilt, and Mattila's Cone-Avoidance Lemma

Finite projection nets on the orthogonal-projection Grassmannian, equidimensional cone tilt and
perturbation estimates, Lipschitz graphs over linear subspaces (`MeasureTheory.subspaceGraph`),
Mattila's Lemma 15.13 decomposing locally cone-avoiding sets into countably many Lipschitz graphs,
and planar positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`:

1. **Grassmannian finite $\delta$-nets (`MeasureTheory.exists_finset_submodule_projection_net`,
   `MeasureTheory.exists_nonempty_finset_submodule_projection_net`)**:
   compactness of `projectionGrassmannian E k` yields finite $\delta$-nets of $k$-dimensional
   subspaces in operator norm.
2. **Equidimensional cone symmetry, tilt bound, and perturbation**:
   mutual cone symmetry (`subset_closedCone_symm_of_finrank_eq`), sharp operator-norm tilt bound
   `‖W.starProjection - V.starProjection‖ ≤ Real.sin s`
   (`norm_starProjection_sub_le_of_subset_closedCone`), Lipschitz variation of subspace distance
   (`abs_infDist_sub_le_norm_starProjection_sub`), and open/closed cone nesting and avoidance
   transfer under projection proximity (`closedCone_subset_closedCone_of_norm_sub_le`,
   `openCone_subset_openCone_of_norm_sub_le`, `notMem_openCone_of_notMem_openCone`,
   `notMem_closedCone_of_notMem_closedCone`).
3. **Subspace graphs and Mattila Lemma 15.13**:
   graphs `subspaceGraph Φ A` and linear graph subspaces `subspaceGraphLinearSubspace L`
   identified with `lipschitzGraph Φ A` and `lipschitzGraphLinearSubspace L` via
   `V.orthogonalDecomposition.symm`, bi-Lipschitz parametrization
   (`biLipschitzOnWith_subspaceGraph`), strict and Hausdorff rectifiability, cone containment
   (`subspaceGraph_subset_closedCone`), and Mattila's cone-avoidance decomposition
   (`exists_lipschitzGraph_cover_of_local_cone_avoidance_of_nonneg`,
   `exists_lipschitzGraph_cover_of_local_cone_avoidance`,
   `exists_subspaceGraph_univ_cover_of_local_cone_avoidance`) via Kirszbraun's extension theorem,
   yielding `isCountableLipschitzImage_of_local_cone_avoidance` and
   `countablyRectifiable_of_local_cone_avoidance`.
4. **Planar witnesses and sharpness (`EuclideanSpace ℝ (Fin 2)`)**:
   the non-linear sine graph `planarSineCurve` illustrating Mattila Lemma 15.13
   (`planarSineCurve_cone_avoidance_and_rectifiable`), and equal-dimension sharpness of the tilt
   bound (`bot_subset_closedCone_norm_sub_sharpness`).

## Main declarations

- `MeasureTheory.exists_finset_submodule_projection_net`,
  `MeasureTheory.exists_nonempty_finset_submodule_projection_net`
- `MeasureTheory.subset_closedCone_symm_of_finrank_eq`,
  `MeasureTheory.norm_starProjection_sub_le_of_subset_closedCone`,
  `MeasureTheory.abs_infDist_sub_le_norm_starProjection_sub`,
  `MeasureTheory.closedCone_subset_closedCone_of_norm_sub_le`,
  `MeasureTheory.openCone_subset_openCone_of_norm_sub_le`,
  `MeasureTheory.notMem_openCone_of_notMem_openCone`,
  `MeasureTheory.notMem_closedCone_of_notMem_closedCone`
- `MeasureTheory.subspaceGraph`, `MeasureTheory.subspaceGraph_def`,
  `MeasureTheory.mem_subspaceGraph_iff`, `MeasureTheory.subspaceGraphLinearSubspace`,
  `MeasureTheory.subspaceGraphLinearSubspace_def`,
  `MeasureTheory.mem_subspaceGraphLinearSubspace_iff`,
  `MeasureTheory.subspaceGraph_eq_image_lipschitzGraph`,
  `MeasureTheory.orthogonalDecomposition_image_subspaceGraph`,
  `MeasureTheory.biLipschitzOnWith_subspaceGraph`,
  `MeasureTheory.isCountableLipschitzImage_subspaceGraph`,
  `MeasureTheory.countablyRectifiable_subspaceGraph`,
  `MeasureTheory.subspaceGraph_subset_closedCone`
- `MeasureTheory.exists_lipschitzGraph_cover_of_local_cone_avoidance_of_nonneg`,
  `MeasureTheory.exists_lipschitzGraph_cover_of_local_cone_avoidance`,
  `MeasureTheory.exists_subspaceGraph_univ_cover_of_local_cone_avoidance`,
  `MeasureTheory.isCountableLipschitzImage_of_local_cone_avoidance`,
  `MeasureTheory.countablyRectifiable_of_local_cone_avoidance`
- `MeasureTheory.planarSineCurve`, `MeasureTheory.planarSineCurve_def`,
  `MeasureTheory.planarSineCurve_cone_avoidance_and_rectifiable`,
  `MeasureTheory.bot_subset_closedCone_norm_sub_sharpness`
-/

public section

open Filter Function Metric Module Set Topology
open scoped InnerProductSpace NNReal

namespace MeasureTheory

section ExplicitProjectionNets

/-- **Grassmannian finite $\delta$-net**: for every dimension `k : ℕ` and every `δ > 0`, there
exists a finite set `F : Finset (Submodule ℝ E)` of `k`-dimensional subspaces such that every
`k`-dimensional subspace `W` has some `V ∈ F` with `‖W.starProjection - V.starProjection‖ ≤ δ`. -/
theorem exists_finset_submodule_projection_net (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Submodule ℝ E), (∀ V ∈ F, Module.finrank ℝ V = k) ∧
      ∀ W : Submodule ℝ E, Module.finrank ℝ W = k →
        ∃ V ∈ F, ‖W.starProjection - V.starProjection‖ ≤ δ := by
  classical
  have hcov : projectionGrassmannian E k ⊆ ⋃ P ∈ projectionGrassmannian E k, Metric.ball P δ :=
    fun P hP ↦ mem_iUnion₂.mpr ⟨P, hP, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ :=
    isCompact_projectionGrassmannian.elim_finite_subcover_image
      (fun P _ ↦ Metric.isOpen_ball) hcov
  refine ⟨hs_fin.toFinset.image fun P : E →L[ℝ] E ↦ LinearMap.range P.toLinearMap,
    fun V hV ↦ ?_, fun W hW ↦ ?_⟩
  · obtain ⟨P, hPs, rfl⟩ := Finset.mem_image.mp hV
    exact finrank_range_of_mem_projectionGrassmannian (hs_sub (hs_fin.mem_toFinset.mp hPs))
  · obtain ⟨P, hPs, hball⟩ := mem_iUnion₂.mp
      (hs_cov (starProjection_mem_projectionGrassmannian_iff.mpr hW))
    refine ⟨LinearMap.range P.toLinearMap,
      Finset.mem_image.mpr ⟨P, hs_fin.mem_toFinset.mpr hPs, rfl⟩, ?_⟩
    rw [starProjection_range_eq_self_of_mem_projectionGrassmannian (hs_sub hPs), ← dist_eq_norm]
    exact (Metric.mem_ball.mp hball).le

/-- Nonempty variant of `exists_finset_submodule_projection_net` when
`k ≤ Module.finrank ℝ E`. -/
theorem exists_nonempty_finset_submodule_projection_net (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Submodule ℝ E), F.Nonempty ∧ (∀ V ∈ F, Module.finrank ℝ V = k) ∧
      ∀ W : Submodule ℝ E, Module.finrank ℝ W = k →
        ∃ V ∈ F, ‖W.starProjection - V.starProjection‖ ≤ δ := by
  obtain ⟨F, hF_dim, hF_net⟩ := exists_finset_submodule_projection_net E k hδ
  obtain ⟨P, hP⟩ := (nonempty_projectionGrassmannian_iff (E := E) (k := k)).mpr hk
  obtain ⟨V, hVF, _⟩ := hF_net (LinearMap.range P.toLinearMap)
    (finrank_range_of_mem_projectionGrassmannian hP)
  exact ⟨F, ⟨V, hVF⟩, hF_dim, hF_net⟩

end ExplicitProjectionNets

section GrassmannianNets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mutual cone symmetry for equidimensional subspaces: if
`Module.finrank ℝ W = Module.finrank ℝ V`, `0 ≤ s < π / 2`, and `(W : Set E) ⊆ closedCone 0 V s`,
then `(V : Set E) ⊆ closedCone 0 W s`. -/
theorem subset_closedCone_symm_of_finrank_eq {W V : Submodule ℝ E}
    (hdim : Module.finrank ℝ W = Module.finrank ℝ V) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < Real.pi / 2) (hsub : (W : Set E) ⊆ closedCone 0 V s) :
    (V : Set E) ⊆ closedCone 0 W s := by
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩
  have hT_inj : Function.Injective (V.orthogonalProjectionOnto.toLinearMap.comp W.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_orth : (w : E) ∈ Vᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hw
    have hw_cone := mem_closedCone_iff_norm_starProjection.mp (hsub w.2)
    rw [sub_zero, Submodule.starProjection_eq_self_iff.mpr hw_orth] at hw_cone
    have hsin_lt : Real.sin s < 1 := (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hs.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hs).trans_eq Real.sin_pi_div_two
    exact Subtype.ext (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (w : E)]))
  have hT_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hT_inj
  intro v hv
  obtain ⟨w, hw⟩ := hT_surj ⟨v, hv⟩
  have hVw : V.starProjection (w : E) = v := congrArg Subtype.val hw
  have hcos_w : Real.cos s * ‖(w : E)‖ ≤ ‖v‖ := by
    simpa only [sub_zero, hVw] using
      (mem_closedCone_iff_cos_le_norm_starProjection hs0 hs.le).mp (hsub w.2)
  have hinner_v : ‖v‖ ^ 2 ≤ ‖W.starProjection v‖ * ‖(w : E)‖ := by
    calc ‖v‖ ^ 2 = ⟪v, V.starProjection (w : E)⟫_ℝ := by
          rw [hVw, real_inner_self_eq_norm_sq]
      _ = ⟪V.starProjection v, (w : E)⟫_ℝ :=
          (V.inner_starProjection_left_eq_right v (w : E)).symm
      _ = ⟪W.starProjection (w : E), v⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hv,
            Submodule.starProjection_eq_self_iff.mpr w.2, real_inner_comm]
      _ = ⟪W.starProjection v, (w : E)⟫_ℝ := by
          rw [W.inner_starProjection_left_eq_right, real_inner_comm]
      _ ≤ ‖W.starProjection v‖ * ‖(w : E)‖ := real_inner_le_norm _ _
  have hcos_v : Real.cos s * ‖v‖ ≤ ‖W.starProjection v‖ := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hv_pos := norm_pos_iff.mpr hv0
      have hmul : Real.cos s * ‖v‖ ^ 2 ≤ ‖W.starProjection v‖ * ‖v‖ := by
        calc Real.cos s * ‖v‖ ^ 2 ≤ Real.cos s * (‖W.starProjection v‖ * ‖(w : E)‖) :=
              mul_le_mul_of_nonneg_left hinner_v hcos_pos.le
          _ = ‖W.starProjection v‖ * (Real.cos s * ‖(w : E)‖) := by ring
          _ ≤ ‖W.starProjection v‖ * ‖v‖ := mul_le_mul_of_nonneg_left hcos_w (norm_nonneg _)
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmul) hv_pos
  exact (mem_closedCone_iff_cos_le_norm_starProjection hs0 hs.le).mpr (by simpa only [sub_zero])

/-- **Sharp equidimensional cone-to-projection tilt bound**: if
`Module.finrank ℝ W = Module.finrank ℝ V`, `0 ≤ s < π / 2`, and `(W : Set E) ⊆ closedCone 0 V s`,
then `‖W.starProjection - V.starProjection‖ ≤ Real.sin s`. -/
theorem norm_starProjection_sub_le_of_subset_closedCone {W V : Submodule ℝ E}
    (hdim : Module.finrank ℝ W = Module.finrank ℝ V) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < Real.pi / 2) (hsub : (W : Set E) ⊆ closedCone 0 V s) :
    ‖W.starProjection - V.starProjection‖ ≤ Real.sin s := by
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.le.trans (by linarith [Real.pi_pos]))
  have hsymm := subset_closedCone_symm_of_finrank_eq hdim hs0 hs hsub
  refine ContinuousLinearMap.opNorm_le_bound _ hsin_nn fun x ↦ ?_
  let y : E := V.starProjection (Wᗮ.starProjection x)
  have hyV : y ∈ V := V.starProjection_apply_mem _
  have hy_cone := mem_closedCone_iff_norm_starProjection.mp (hsymm hyV)
  rw [sub_zero] at hy_cone
  have hy_norm : ‖y‖ ≤ Real.sin s * ‖Wᗮ.starProjection x‖ := by
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp only [hy0, norm_zero]; exact mul_nonneg hsin_nn (norm_nonneg _)
    · have hy_sq : ‖y‖ ^ 2 ≤ (Real.sin s * ‖y‖) * ‖Wᗮ.starProjection x‖ := by
        calc ‖y‖ ^ 2 = ⟪y, V.starProjection (Wᗮ.starProjection x)⟫_ℝ :=
              (real_inner_self_eq_norm_sq y).symm
          _ = ⟪V.starProjection y, Wᗮ.starProjection x⟫_ℝ :=
              (V.inner_starProjection_left_eq_right _ _).symm
          _ = ⟪y, Wᗮ.starProjection (Wᗮ.starProjection x)⟫_ℝ := by
              rw [Submodule.starProjection_eq_self_iff.mpr hyV,
                Submodule.starProjection_eq_self_iff.mpr (Wᗮ.starProjection_apply_mem x)]
          _ = ⟪Wᗮ.starProjection y, Wᗮ.starProjection x⟫_ℝ :=
              (Wᗮ.inner_starProjection_left_eq_right _ _).symm
          _ ≤ ‖Wᗮ.starProjection y‖ * ‖Wᗮ.starProjection x‖ := real_inner_le_norm _ _
          _ ≤ (Real.sin s * ‖y‖) * ‖Wᗮ.starProjection x‖ :=
              mul_le_mul_of_nonneg_right hy_cone (norm_nonneg _)
      exact le_of_mul_le_mul_left (by nlinarith [norm_pos_iff.mpr hy0]) (norm_pos_iff.mpr hy0)
  have hcomp₁ : V.starProjection (W.starProjection x - V.starProjection x) = -y := by
    have hx_split : W.starProjection x - x = -Wᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val]; abel
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x),
      ← map_sub, hx_split, map_neg]
  have h0 : Vᗮ.starProjection (V.starProjection x) = 0 :=
    (Vᗮ.starProjection_apply_eq_zero_iff).mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact V.starProjection_apply_mem x)
  have hcomp₂ : Vᗮ.starProjection (W.starProjection x - V.starProjection x) =
      Vᗮ.starProjection (W.starProjection x) := by rw [map_sub, h0, sub_zero]
  have hw_cone := mem_closedCone_iff_norm_starProjection.mp (hsub (W.starProjection_apply_mem x))
  rw [sub_zero] at hw_cone
  have hsq_le : ‖(W.starProjection - V.starProjection) x‖ ^ 2 ≤ (Real.sin s * ‖x‖) ^ 2 := by
    rw [sub_apply,
      V.norm_sq_eq_add_norm_sq_starProjection (W.starProjection x - V.starProjection x),
      hcomp₁, hcomp₂, norm_neg, mul_pow, W.norm_sq_eq_add_norm_sq_starProjection x]
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2).trans_eq (mul_pow _ _ 2)
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) hw_cone 2).trans_eq (mul_pow _ _ 2)
    linarith
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg hsin_nn (norm_nonneg x)))

/-- Lipschitz variation of subspace distance with respect to orthogonal projection difference. -/
theorem abs_infDist_sub_le_norm_starProjection_sub (V W : Submodule ℝ E) (y : E) :
    |infDist y (V : Set E) - infDist y (W : Set E)| ≤
      ‖V.starProjection - W.starProjection‖ * ‖y‖ := by
  rw [← norm_orth_starProjection_eq_infDist V y, ← norm_orth_starProjection_eq_infDist W y]
  have hdiff : Vᗮ.starProjection y - Wᗮ.starProjection y =
      (W.starProjection - V.starProjection) y := by simp [Submodule.starProjection_orthogonal_val]
  calc |‖Vᗮ.starProjection y‖ - ‖Wᗮ.starProjection y‖|
      ≤ ‖Vᗮ.starProjection y - Wᗮ.starProjection y‖ := abs_norm_sub_norm_le _ _
    _ = ‖(W.starProjection - V.starProjection) y‖ := by rw [hdiff]
    _ ≤ ‖W.starProjection - V.starProjection‖ * ‖y‖ :=
        (W.starProjection - V.starProjection).le_opNorm y
    _ = ‖V.starProjection - W.starProjection‖ * ‖y‖ := by rw [norm_sub_rev]

/-- Cone nesting under projection closeness: if `‖V.starProjection - W.starProjection‖ ≤ a` and
`Real.sin t + a ≤ Real.sin s`, then `closedCone z V t ⊆ closedCone z W s`. -/
theorem closedCone_subset_closedCone_of_norm_sub_le (z : E) {V W : Submodule ℝ E} {a t s : ℝ}
    (hVW : ‖V.starProjection - W.starProjection‖ ≤ a) (ha : Real.sin t + a ≤ Real.sin s) :
    closedCone z V t ⊆ closedCone z W s := fun y hy ↦ by
  rw [mem_closedCone_iff, dist_eq_norm] at hy ⊢
  have hdiff := (abs_le.mp (abs_infDist_sub_le_norm_starProjection_sub V W (y - z))).1
  have hmul := mul_le_mul_of_nonneg_right hVW (norm_nonneg (y - z))
  calc infDist (y - z) (W : Set E)
      ≤ infDist (y - z) (V : Set E) + ‖V.starProjection - W.starProjection‖ * ‖y - z‖ := by
          linarith
    _ ≤ (Real.sin t + a) * ‖y - z‖ := by linarith
    _ ≤ Real.sin s * ‖y - z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)

/-- Open-cone nesting under projection closeness: if `‖V.starProjection - W.starProjection‖ ≤ a`
and `Real.sin t + a ≤ Real.sin s`, then `openCone z V t ⊆ openCone z W s`. -/
theorem openCone_subset_openCone_of_norm_sub_le (z : E) {V W : Submodule ℝ E} {a t s : ℝ}
    (hVW : ‖V.starProjection - W.starProjection‖ ≤ a) (ha : Real.sin t + a ≤ Real.sin s) :
    openCone z V t ⊆ openCone z W s := fun y hy ↦ by
  rw [mem_openCone_iff, dist_eq_norm] at hy ⊢
  have hpos : 0 < ‖y - z‖ := by
    by_contra hle
    have h0 : ‖y - z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hy
    exact (not_lt_of_ge infDist_nonneg) hy
  have hdiff := (abs_le.mp (abs_infDist_sub_le_norm_starProjection_sub V W (y - z))).1
  have hmul := mul_le_mul_of_nonneg_right hVW (norm_nonneg (y - z))
  calc infDist (y - z) (W : Set E)
      ≤ infDist (y - z) (V : Set E) + ‖V.starProjection - W.starProjection‖ * ‖y - z‖ := by
          linarith
    _ < (Real.sin t + a) * ‖y - z‖ := by linarith
    _ ≤ Real.sin s * ‖y - z‖ := mul_le_mul_of_nonneg_right ha hpos.le

/-- Contrapositive open-cone avoidance transfer: if `‖V.starProjection - W.starProjection‖ ≤ a`,
`a + Real.sin t ≤ Real.sin s`, and `y ∉ openCone z W s`, then `y ∉ openCone z V t`. -/
theorem notMem_openCone_of_notMem_openCone {z y : E} {V W : Submodule ℝ E} {a t s : ℝ}
    (hVW : ‖V.starProjection - W.starProjection‖ ≤ a) (ha : a + Real.sin t ≤ Real.sin s)
    (hy : y ∉ openCone z W s) : y ∉ openCone z V t :=
  fun hyV ↦ hy (openCone_subset_openCone_of_norm_sub_le z hVW (by linarith) hyV)

/-- Contrapositive closed-cone avoidance transfer: if `‖V.starProjection - W.starProjection‖ ≤ a`,
`a + Real.sin t ≤ Real.sin s`, and `y ∉ closedCone z W s`, then `y ∉ closedCone z V t`. -/
theorem notMem_closedCone_of_notMem_closedCone {z y : E} {V W : Submodule ℝ E} {a t s : ℝ}
    (hVW : ‖V.starProjection - W.starProjection‖ ≤ a) (ha : a + Real.sin t ≤ Real.sin s)
    (hy : y ∉ closedCone z W s) : y ∉ closedCone z V t :=
  fun hyV ↦ hy (closedCone_subset_closedCone_of_norm_sub_le z hVW (by linarith) hyV)

end GrassmannianNets

section SubspaceGraphsBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Graph of a map `Φ : V → Vᗮ` over a subset `A ⊆ V`, embedded inside `E` via
`v ↦ (v : E) + (Φ v : E)`. -/
def subspaceGraph {V : Submodule ℝ E} (Φ : V → Vᗮ) (A : Set V) : Set E :=
  (fun v : V ↦ (v : E) + (Φ v : E)) '' A

/-- Definitional unfolding of `MeasureTheory.subspaceGraph`. -/
theorem subspaceGraph_def {V : Submodule ℝ E} (Φ : V → Vᗮ) (A : Set V) :
    subspaceGraph Φ A = (fun v : V ↦ (v : E) + (Φ v : E)) '' A := by rfl

/-- Membership characterization for `MeasureTheory.subspaceGraph`. -/
@[simp, grind =]
theorem mem_subspaceGraph_iff {V : Submodule ℝ E} {Φ : V → Vᗮ} {A : Set V} {x : E} :
    x ∈ subspaceGraph Φ A ↔ ∃ v ∈ A, (v : E) + (Φ v : E) = x := Iff.rfl

end SubspaceGraphsBasic

section SubspaceGraphsAndMattila1513

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear graph subspace inside `E` associated with a continuous linear map `L : V →L[ℝ] Vᗮ`,
obtained by transporting `lipschitzGraphLinearSubspace L` along `V.orthogonalDecomposition.symm`.
-/
noncomputable def subspaceGraphLinearSubspace {V : Submodule ℝ E} (L : V →L[ℝ] Vᗮ) :
    Submodule ℝ E :=
  (lipschitzGraphLinearSubspace L).map V.orthogonalDecomposition.symm.toLinearMap

/-- Definitional unfolding of `MeasureTheory.subspaceGraphLinearSubspace`. -/
theorem subspaceGraphLinearSubspace_def {V : Submodule ℝ E} (L : V →L[ℝ] Vᗮ) :
    subspaceGraphLinearSubspace L =
      (lipschitzGraphLinearSubspace L).map V.orthogonalDecomposition.symm.toLinearMap := by rfl

/-- Membership characterization for `MeasureTheory.subspaceGraphLinearSubspace`. -/
@[simp, grind =]
theorem mem_subspaceGraphLinearSubspace_iff {V : Submodule ℝ E} {L : V →L[ℝ] Vᗮ} {x : E} :
    x ∈ subspaceGraphLinearSubspace L ↔
      Vᗮ.orthogonalProjectionOnto x = L (V.orthogonalProjectionOnto x) := by
  rw [subspaceGraphLinearSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_lipschitzGraphLinearSubspace] at hp
    have h1 : V.orthogonalProjectionOnto (V.orthogonalDecomposition.symm p) = p.ofLp.1 := by
      rw [← V.fst_orthogonalDecomposition_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
    have h2 : Vᗮ.orthogonalProjectionOnto (V.orthogonalDecomposition.symm p) = p.ofLp.2 := by
      rw [← V.snd_orthogonalDecomposition_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
    change Vᗮ.orthogonalProjectionOnto (V.orthogonalDecomposition.symm p) =
      L (V.orthogonalProjectionOnto (V.orthogonalDecomposition.symm p))
    rw [h1, h2, hp]
  · intro h
    refine ⟨V.orthogonalDecomposition x, ?_, V.orthogonalDecomposition.symm_apply_apply x⟩
    rw [mem_lipschitzGraphLinearSubspace]
    simpa [V.orthogonalDecomposition_apply] using h

/-- Image of `lipschitzGraph Φ A ⊆ WithLp 2 (V × Vᗮ)` under `V.orthogonalDecomposition.symm`
equals `subspaceGraph Φ A`. -/
theorem subspaceGraph_eq_image_lipschitzGraph {V : Submodule ℝ E} (Φ : V → Vᗮ) (A : Set V) :
    V.orthogonalDecomposition.symm '' lipschitzGraph Φ A = subspaceGraph Φ A := by
  rw [lipschitzGraph_def, subspaceGraph_def, image_image]
  exact image_congr fun _ _ ↦ by simp

/-- Image of `subspaceGraph Φ A ⊆ E` under `V.orthogonalDecomposition` equals
`lipschitzGraph Φ A ⊆ WithLp 2 (V × Vᗮ)`. -/
theorem orthogonalDecomposition_image_subspaceGraph {V : Submodule ℝ E} (Φ : V → Vᗮ) (A : Set V) :
    V.orthogonalDecomposition '' subspaceGraph Φ A = lipschitzGraph Φ A := by
  rw [← subspaceGraph_eq_image_lipschitzGraph]
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [LinearIsometryEquiv.apply_symm_apply]
  · intro hp
    exact ⟨V.orthogonalDecomposition.symm p, ⟨p, hp, rfl⟩,
      V.orthogonalDecomposition.apply_symm_apply p⟩

/-- For `LipschitzOnWith K Φ A`, the graph map `v ↦ (v : E) + (Φ v : E)` is
`(1, Real.toNNReal √(1 + (K : ℝ) ^ 2))`-bi-Lipschitz on `A`. -/
theorem biLipschitzOnWith_subspaceGraph {V : Submodule ℝ E} {Φ : V → Vᗮ} {A : Set V}
    {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ A) :
    BiLipschitzOnWith 1 (Real.toNNReal √(1 + (K : ℝ) ^ 2))
      (fun v : V ↦ (v : E) + (Φ v : E)) A := by
  have hbi := biLipschitzOnWith_iff_dist.mp (biLipschitzOnWith_lipschitzGraph hΦ)
  rw [biLipschitzOnWith_iff_dist]
  intro u hu v hv
  have h_eq (w : V) : (w : E) + (Φ w : E) =
      V.orthogonalDecomposition.symm (WithLp.toLp 2 (w, Φ w)) := by simp
  simpa only [h_eq, V.orthogonalDecomposition.symm.isometry.dist_eq] using hbi u hu v hv

/-- A Lipschitz graph `subspaceGraph Φ A` over `V` is strictly countably
`(finrank ℝ V)`-rectifiable. -/
theorem isCountableLipschitzImage_subspaceGraph {V : Submodule ℝ E} {Φ : V → Vᗮ} {A : Set V}
    {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ A) :
    IsCountableLipschitzImage (Module.finrank ℝ V) (subspaceGraph Φ A) := by
  rw [← subspaceGraph_eq_image_lipschitzGraph]
  exact (IsCountableLipschitzImage.isometryEquiv_image_iff
    (e := V.orthogonalDecomposition.symm.toIsometryEquiv)).mpr
      (isCountableLipschitzImage_lipschitzGraph hΦ)

/-- A Lipschitz graph `subspaceGraph Φ A` over `V` is countably `(finrank ℝ V)`-rectifiable. -/
theorem countablyRectifiable_subspaceGraph [MeasurableSpace E] [BorelSpace E]
    {V : Submodule ℝ E} {Φ : V → Vᗮ} {A : Set V} {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ A) :
    TauCeti.CountablyRectifiable (Module.finrank ℝ V) (subspaceGraph Φ A) :=
  (isCountableLipschitzImage_subspaceGraph hΦ).countablyRectifiable

/-- A `(tan s)`-Lipschitz graph `subspaceGraph Φ A` over `V` lies in `closedCone x V s` for every
base point `x ∈ subspaceGraph Φ A`. -/
theorem subspaceGraph_subset_closedCone {V : Submodule ℝ E} {Φ : V → Vᗮ} {A : Set V}
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hΦ : LipschitzOnWith (Real.toNNReal (Real.tan s)) Φ A)
    {x : E} (hx : x ∈ subspaceGraph Φ A) :
    subspaceGraph Φ A ⊆ closedCone x V s := by
  obtain ⟨u, hu, rfl⟩ := hx
  rintro _ ⟨v, hv, rfl⟩
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.le.trans (by linarith [Real.pi_pos]))
  have htan_nn : 0 ≤ Real.tan s := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin_nn hcos_pos.le
  rw [mem_closedCone_iff_norm_starProjection_le_tan hs0 hs]
  have hsplit : (v : E) + (Φ v : E) - ((u : E) + (Φ u : E)) =
      ((v - u : V) : E) + ((Φ v - Φ u : Vᗮ) : E) := by simp only [Submodule.coe_sub]; abel
  have hV : V.starProjection (((v - u : V) : E) + ((Φ v - Φ u : Vᗮ) : E)) =
      ((v - u : V) : E) := by
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr (v - u).2,
      (V.starProjection_apply_eq_zero_iff).mpr (Φ v - Φ u).2, add_zero]
  have hVo : Vᗮ.starProjection (((v - u : V) : E) + ((Φ v - Φ u : Vᗮ) : E)) =
      ((Φ v - Φ u : Vᗮ) : E) := by
    rw [map_add, (Vᗮ.starProjection_apply_eq_zero_iff).mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact (v - u).2), zero_add,
      Submodule.starProjection_eq_self_iff.mpr (Φ v - Φ u).2]
  rw [hsplit, hV, hVo]
  simpa [dist_eq_norm, Real.coe_toNNReal _ htan_nn] using hΦ.dist_le_mul v hv u hu

/-- **Mattila Lemma 15.13 (nonnegative-angle form)**: if `S ⊆ E` locally avoids the
complementary cone of angle `s ∈ [0, π / 2)` around `V`
(`∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s`), then `S` is covered by countably
many `(tan s)`-Lipschitz graphs over `V`. -/
theorem exists_lipschitzGraph_cover_of_local_cone_avoidance_of_nonneg (S : Set E)
    (V : Submodule ℝ E) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s) :
    ∃ (A : ℕ → Set V) (Φ : ℕ → V → Vᗮ),
      (∀ i, LipschitzWith (Real.toNNReal (Real.tan s)) (Φ i)) ∧
        S ⊆ ⋃ i, (fun v : V ↦ (v : E) + (Φ i v : E)) '' A i := by
  classical
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.le.trans (by linarith [Real.pi_pos]))
  have htan_nn : 0 ≤ Real.tan s := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin_nn hcos_pos.le
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq E
  let P (m j : ℕ) : Set E :=
    {x ∈ S | S ∩ Metric.ball x (1 / ((m : ℝ) + 1)) ⊆ closedCone x V s} ∩
      Metric.ball (q j) (1 / (2 * ((m : ℝ) + 1)))
  have hP_cov : S ⊆ ⋃ i : ℕ, P (Nat.unpair i).1 (Nat.unpair i).2 := by
    intro x hxS
    obtain ⟨r, hr_pos, hr_sub⟩ := hS x hxS
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hq_dense.closure_eq ▸ mem_univ x)
      (1 / (2 * ((m : ℝ) + 1))) (by positivity)
    refine mem_iUnion.mpr ⟨Nat.pair m j, ?_⟩
    rw [Nat.unpair_pair]
    dsimp only
    exact ⟨⟨hxS, fun y hy ↦ hr_sub ⟨hy.1, (Metric.mem_ball.mp hy.2).trans (by simpa using hm)⟩⟩,
      Metric.mem_ball.mpr (dist_comm x (q j) ▸ hj)⟩
  have hP_cone : ∀ m j : ℕ, ∀ x ∈ P m j, ∀ y ∈ P m j, y ∈ closedCone x V s := by
    intro m j x hx y hy
    have hsum : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have hdist : dist y x < 1 / ((m : ℝ) + 1) := by
      calc dist y x ≤ dist y (q j) + dist (q j) x := dist_triangle y (q j) x
        _ = dist y (q j) + dist x (q j) := by rw [dist_comm (q j) x]
        _ < 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) :=
            add_lt_add (Metric.mem_ball.mp hy.2) (Metric.mem_ball.mp hx.2)
        _ = 1 / ((m : ℝ) + 1) := hsum
    exact hx.1.2 ⟨hy.1.1, Metric.mem_ball.mpr hdist⟩
  have hpatch (i : ℕ) : ∃ (A : Set V) (Φ : V → Vᗮ),
      LipschitzWith (Real.toNNReal (Real.tan s)) Φ ∧
        P (Nat.unpair i).1 (Nat.unpair i).2 ⊆ (fun v : V ↦ (v : E) + (Φ v : E)) '' A := by
    let Q := P (Nat.unpair i).1 (Nat.unpair i).2
    let φ : V → Vᗮ := fun v ↦
      if hv : ∃ x ∈ Q, V.orthogonalProjectionOnto x = v then
        Vᗮ.orthogonalProjectionOnto hv.choose
      else 0
    have hQ_lip_pt : ∀ x ∈ Q, ∀ y ∈ Q,
        ‖Vᗮ.orthogonalProjectionOnto x - Vᗮ.orthogonalProjectionOnto y‖ ≤
          Real.tan s * ‖V.orthogonalProjectionOnto x - V.orthogonalProjectionOnto y‖ := by
      intro x hx y hy
      have hcone := (mem_closedCone_iff_norm_starProjection_le_tan hs0 hs).mp
        (hP_cone (Nat.unpair i).1 (Nat.unpair i).2 y hy x hx)
      rwa [map_sub, map_sub, V.starProjection_apply, V.starProjection_apply,
        Vᗮ.starProjection_apply, Vᗮ.starProjection_apply, ← Submodule.coe_sub,
        ← Submodule.coe_sub, Submodule.norm_coe, Submodule.norm_coe] at hcone
    have hφ_eq : ∀ {x : E} (hx : x ∈ Q), φ (V.orthogonalProjectionOnto x) =
        Vᗮ.orthogonalProjectionOnto x := by
      intro x hx
      have hex : ∃ y ∈ Q, V.orthogonalProjectionOnto y = V.orthogonalProjectionOnto x :=
        ⟨x, hx, rfl⟩
      have hite : φ (V.orthogonalProjectionOnto x) = Vᗮ.orthogonalProjectionOnto hex.choose :=
        dite_eq_left hex
      rw [hite]
      have hdiff0 := hQ_lip_pt hex.choose hex.choose_spec.1 x hx
      rw [hex.choose_spec.2, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero]
        at hdiff0
      exact hdiff0
    have hφ_lip :
        LipschitzOnWith (Real.toNNReal (Real.tan s)) φ (V.orthogonalProjectionOnto '' Q) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x, hxQ, rfl⟩ _ ⟨y, hyQ, rfl⟩
      rw [hφ_eq hxQ, hφ_eq hyQ, Real.coe_toNNReal _ htan_nn, dist_eq_norm, dist_eq_norm]
      exact hQ_lip_pt x hxQ y hyQ
    obtain ⟨Φ, hΦ_lip, hΦ_eq⟩ := hφ_lip.exists_kirszbraun_extension
    refine ⟨V.orthogonalProjectionOnto '' Q, Φ, hΦ_lip, fun x hxQ ↦
      ⟨V.orthogonalProjectionOnto x, ⟨x, hxQ, rfl⟩, ?_⟩⟩
    dsimp only
    rw [hΦ_eq ⟨x, hxQ, rfl⟩, hφ_eq hxQ]
    have horth := V.starProjection_add_starProjection_orthogonal x
    rwa [V.starProjection_apply, Vᗮ.starProjection_apply] at horth
  choose A Φ hΦ_lip hΦ_cov using hpatch
  exact ⟨A, Φ, hΦ_lip, hP_cov.trans (iUnion_mono hΦ_cov)⟩

/-- **Mattila Lemma 15.13**: if `S ⊆ E` locally avoids the complementary cone of angle
`s ∈ (0, π / 2)` around `V` (`∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s`), then
`S` is covered by countably many `(tan s)`-Lipschitz graphs over `V`. -/
theorem exists_lipschitzGraph_cover_of_local_cone_avoidance (S : Set E) (V : Submodule ℝ E)
    {s : ℝ} (hs0 : 0 < s) (hs : s < Real.pi / 2)
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s) :
    ∃ (A : ℕ → Set V) (Φ : ℕ → V → Vᗮ),
      (∀ i, LipschitzWith (Real.toNNReal (Real.tan s)) (Φ i)) ∧
        S ⊆ ⋃ i, (fun v : V ↦ (v : E) + (Φ i v : E)) '' A i :=
  exists_lipschitzGraph_cover_of_local_cone_avoidance_of_nonneg S V hs0.le hs hS

/-- Full-domain `subspaceGraph` corollary of Mattila Lemma 15.13: if `S ⊆ E` satisfies
`∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s` for `s ∈ [0, π / 2)`, then `S` is
covered by countably many global `(tan s)`-Lipschitz graphs `subspaceGraph (Φ i) Set.univ` over
`V`. -/
theorem exists_subspaceGraph_univ_cover_of_local_cone_avoidance (S : Set E) (V : Submodule ℝ E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s) :
    ∃ Φ : ℕ → V → Vᗮ,
      (∀ i, LipschitzWith (Real.toNNReal (Real.tan s)) (Φ i)) ∧
        S ⊆ ⋃ i, subspaceGraph (Φ i) Set.univ := by
  obtain ⟨A, Φ, hΦ, hcov⟩ :=
    exists_lipschitzGraph_cover_of_local_cone_avoidance_of_nonneg S V hs0 hs hS
  refine ⟨Φ, hΦ, hcov.trans (iUnion_mono fun i ↦ ?_)⟩
  rw [subspaceGraph_def]
  exact image_mono (subset_univ _)

/-- Local cone avoidance around `V` implies strict countable `(Module.finrank ℝ V)`-rectifiability
(`IsCountableLipschitzImage`). -/
theorem isCountableLipschitzImage_of_local_cone_avoidance (S : Set E) (V : Submodule ℝ E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s) :
    IsCountableLipschitzImage (Module.finrank ℝ V) S := by
  obtain ⟨A, Φ, hΦ, hcov⟩ :=
    exists_lipschitzGraph_cover_of_local_cone_avoidance_of_nonneg S V hs0 hs hS
  exact (IsCountableLipschitzImage.iUnion fun i ↦
    isCountableLipschitzImage_subspaceGraph (hΦ i).lipschitzOnWith).mono hcov

/-- Local cone avoidance around `V` implies countable `(Module.finrank ℝ V)`-rectifiability
(`TauCeti.CountablyRectifiable`). -/
theorem countablyRectifiable_of_local_cone_avoidance [MeasurableSpace E] [BorelSpace E]
    (S : Set E) (V : Submodule ℝ E) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.pi / 2)
    (hS : ∀ x ∈ S, ∃ r > 0, S ∩ Metric.ball x r ⊆ closedCone x V s) :
    TauCeti.CountablyRectifiable (Module.finrank ℝ V) S :=
  (isCountableLipschitzImage_of_local_cone_avoidance S V hs0 hs hS).countablyRectifiable

end SubspaceGraphsAndMattila1513

section PlanarWitnesses

/-- Non-linear sine graph `{(t, (1/2) sin t) | t ∈ ℝ}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSineCurve : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun t : ℝ ↦ WithLp.toLp 2 ![t, (1 / 2 : ℝ) * Real.sin t]

/-- Definitional unfolding of `MeasureTheory.planarSineCurve`. -/
theorem planarSineCurve_def :
    planarSineCurve = Set.range fun t : ℝ ↦ WithLp.toLp 2 ![t, (1 / 2 : ℝ) * Real.sin t] := by
  rfl

/-- Positive witness for Mattila Lemma 15.13: `planarSineCurve` satisfies global cone avoidance
around `planarConeAxis` at angle `π / 4`, hence is `IsCountableLipschitzImage 1` and
`TauCeti.CountablyRectifiable 1`, and is not `IsCountableLipschitzImage 0`. -/
theorem planarSineCurve_cone_avoidance_and_rectifiable :
    (∀ x ∈ planarSineCurve, ∀ y ∈ planarSineCurve,
        y ∈ closedCone x planarConeAxis (Real.pi / 4)) ∧
      IsCountableLipschitzImage 1 planarSineCurve ∧
      TauCeti.CountablyRectifiable 1 planarSineCurve ∧
      ¬ IsCountableLipschitzImage 0 planarSineCurve := by
  have hcone : ∀ x ∈ planarSineCurve, ∀ y ∈ planarSineCurve,
      y ∈ closedCone x planarConeAxis (Real.pi / 4) := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
    rw [mem_closedCone_iff_norm_starProjection_le_tan (by positivity) (by linarith [Real.pi_pos]),
      Real.tan_pi_div_four, one_mul, map_sub, map_sub, starProjection_planarConeAxis,
      starProjection_planarConeAxis, starProjection_orth_planarConeAxis,
      starProjection_orth_planarConeAxis,
      show EuclideanSpace.single (1 : Fin 2) ((WithLp.toLp 2 ![t₂, 1 / 2 * Real.sin t₂]) 1) -
        EuclideanSpace.single (1 : Fin 2) ((WithLp.toLp 2 ![t₁, 1 / 2 * Real.sin t₁]) 1) =
        EuclideanSpace.single 1 (1 / 2 * Real.sin t₂ - 1 / 2 * Real.sin t₁) by
          ext i; fin_cases i <;> simp,
      show EuclideanSpace.single (0 : Fin 2) ((WithLp.toLp 2 ![t₂, 1 / 2 * Real.sin t₂]) 0) -
        EuclideanSpace.single (0 : Fin 2) ((WithLp.toLp 2 ![t₁, 1 / 2 * Real.sin t₁]) 0) =
        EuclideanSpace.single 0 (t₂ - t₁) by ext i; fin_cases i <;> simp,
      PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub]
    have hsin : |Real.sin t₂ - Real.sin t₁| ≤ |t₂ - t₁| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul t₂ t₁
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_nonneg (t₂ - t₁)]
  have hrec1 : IsCountableLipschitzImage 1 planarSineCurve := by
    simpa [finrank_planarConeAxis] using
      isCountableLipschitzImage_of_local_cone_avoidance planarSineCurve planarConeAxis
        (by positivity) (by linarith [Real.pi_pos])
        fun x hx ↦ ⟨1, one_pos, fun y hy ↦ hcone x hx y hy.1⟩
  have hnot0 : ¬ IsCountableLipschitzImage 0 planarSineCurve := by
    intro h0
    rw [IsCountableLipschitzImage.zero_iff_countable] at h0
    have himg : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' planarSineCurve = univ := by
      ext t
      exact ⟨fun _ ↦ trivial,
        fun _ ↦ ⟨WithLp.toLp 2 ![t, (1 / 2 : ℝ) * Real.sin t], ⟨t, rfl⟩, by simp⟩⟩
    exact Cardinal.not_countable_real (himg ▸ h0.image _)
  exact ⟨hcone, hrec1, hrec1.countablyRectifiable, hnot0⟩

/-- Sharpness witness showing equal dimension cannot be dropped from
`norm_starProjection_sub_le_of_subset_closedCone`: `(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))`
satisfies `(⊥ : Set _) ⊆ closedCone 0 planarConeAxis (π / 4)` while
`Real.sin (π / 4) < ‖(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection -
  planarConeAxis.starProjection‖`. -/
theorem bot_subset_closedCone_norm_sub_sharpness :
    ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        closedCone 0 planarConeAxis (Real.pi / 4) ∧
      Real.sin (Real.pi / 4) <
        ‖(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection -
          planarConeAxis.starProjection‖ := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact self_mem_closedCone _ _ _
  · have h1 := ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection -
      planarConeAxis.starProjection).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
    have hnorm_ge : 1 ≤ ‖(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection -
        planarConeAxis.starProjection‖ := by
      simpa [sub_apply, starProjection_planarConeAxis, PiLp.norm_single] using h1
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.sin_pi_div_four]
    linarith

end PlanarWitnesses

end MeasureTheory
