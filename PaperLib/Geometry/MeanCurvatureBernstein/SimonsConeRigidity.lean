module

public import PaperLib.Geometry.MeanCurvatureBernstein.FlatConeRigidity
public import PaperLib.Geometry.MeanCurvatureBernstein.PlanarConeRigidity
public import PaperLib.Geometry.MeanCurvatureBernstein.SimonsVanishing

import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein
import PaperLib.Geometry.MeanCurvatureBernstein.CylinderCalibration
import PaperLib.Geometry.MeanCurvatureBernstein.CylinderSlicing
import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
import PaperLib.Geometry.MeanCurvatureBernstein.MinimizerCones
import PaperLib.Geometry.MeanCurvatureBernstein.SimonsBochner
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Simons Cone Rigidity (`m ≤ 6`), De Giorgi's `n = 7` Jump, and Higher-Dimensional Bernstein

This module completes the pure-proof under standard Lean axioms of the Fleming–De
Giorgi–Almgren–Simons higher-dimensional
Bernstein theorem (`n ≤ 7`):

1. **Simons cone classification (`cone_ae_eq_halfSpace_of_le_six`)**: by induction on `m ≤ 6`,
   combining the 1D and 2D base cases (`cone_ae_eq_halfSpace_fin_one`,
   `cone_ae_eq_halfSpace_fin_two`), dimension reduction
   (`isSmoothMinimalCone_of_lower_dim_cone_rigidity`), Simons's curvature vanishing theorem
   (`IsSmoothMinimalCone.smoothSecondFFNormSq_eq_zero`), and flat-component rigidity
   (`IsSmoothMinimalCone.ae_eq_halfSpace_of_flat_component`), every measurable global
   perimeter-minimizing cone `C ⊂ ℝ^{m+1}` (`m ≤ 6`) with `0 ∈ perimeterSupport ⊤ C` agrees a.e.
   with a half-space.
2. **De Giorgi's `n = 7` graphical cone jump (`cone_ae_eq_halfSpace_fin_eight_of_upwardNormal`)**:
   if `C ⊂ ℝ⁸` is a measurable global perimeter-minimizing cone with `0 ∈ perimeterSupport ⊤ C` and
   `0 ≤ ⟪outerNormal ⊤ C x, eLast 7⟫` for `μHE[7]`-a.e. `x ∈ ∂*C`, then `C` is smooth away from `0`
   (by `m = 6` cone rigidity), and `v(z) = ⟪outerNormal ⊤ C z, eLast 7⟫` is a nonnegative solution
   of the Jacobi equation `Δ_g v = -v |A|² ≤ 0` on `perimeterSupport ⊤ C \ {0}`. Either `v ≡ 0`
   (making `C` a vertical cylinder over a 7D minimizing cone, hence a half-space by `m = 6`), or
   `v > 0` at some `z₀ ≠ 0`, in which case Hopf's strong minimum principle forces `v` to be a
   positive constant on the connected component of `z₀`, hence `|A|² ≡ 0` there, and
   `ae_eq_halfSpace_of_flat_component` yields a half-space.
3. **Higher-dimensional Bernstein theorem (`simons_bernstein_minimal_graph_proof`)**: for `n ≤ 7`,
   every entire `C²` minimal graph `u : ℝⁿ → ℝ` has a half-space blow-down cone and is therefore
   globally affine (`isAffineGraphFun_of_blowdown_halfSpace`).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein
open PaperLib.Geometry.MeasureTheory

section ConeRigidityLeSix

/-- In ambient dimension `m + 1 ≥ 2`, if `0 ∈ perimeterSupport ⊤ C`, then `perimeterSupport ⊤ C`
contains a nonzero point (since `ℝ^{m+1} \ {0}` is connected and `{0}` is null). -/
private lemma exists_ne_zero_mem_perimeterSupport {m : ℕ} (hm : 1 ≤ m)
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ perimeterSupport (⊤ : Opens _) C) :
    ∃ z ∈ perimeterSupport (⊤ : Opens _) C, z ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  by_contra hno
  push Not at hno
  have hsupp0 : perimeterSupport (⊤ : Opens _) C ⊆ {0} := fun z hz ↦ hno z hz
  let U : Opens E := ⟨({(0 : E)}ᶜ), isOpen_compl_singleton⟩
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < m + 1 by omega)
  have hU_conn : IsConnected (U : Set E) := isConnected_compl_singleton_of_one_lt_rank hrank 0
  have hU_disj : Disjoint (U : Set E) (perimeterSupport (⊤ : Opens _) C) :=
    Set.disjoint_left.mpr fun z hzU hzs ↦ hzU (hsupp0 hzs)
  have hvol0 : volume ({(0 : E)} : Set E) = 0 := by simp
  obtain ⟨hpos1, hpos2⟩ := h0.2 1 one_pos
  rcases empty_or_full_of_isConnected_disjoint_perimeterSupport hU_conn hU_disj with hE | hF
  · have hsub : C ∩ ball 0 1 ⊆ (C ∩ U) ∪ {0} := fun z ⟨hzC, _⟩ ↦
      if hz0 : z = 0 then Or.inr hz0 else Or.inl ⟨hzC, hz0⟩
    exact hpos1.ne' (measure_mono_null hsub (measure_union_null hE hvol0))
  · have hsub : ball 0 1 \ C ⊆ ((U : Set E) \ C) ∪ {0} := fun z ⟨_, hzC⟩ ↦
      if hz0 : z = 0 then Or.inr hz0 else Or.inl ⟨hz0, hzC⟩
    exact hpos2.ne' (measure_mono_null hsub (measure_union_null hF hvol0))

/-- **Simons cone classification (`m ≤ 6`, ambient dimension `≤ 7`)**: every measurable global
perimeter-minimizing cone `C ⊂ ℝ^{m+1}` (`m ≤ 6`) with `0 ∈ perimeterSupport ⊤ C` agrees a.e.
with a half-space `{z | ⟪z, ν⟫ < 0}` (`‖ν‖ = 1`). -/
theorem cone_ae_eq_halfSpace_of_le_six {m : ℕ} (hm : m ≤ 6)
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC_meas : MeasurableSet C)
    (hC_min : IsPerimeterMinimizerOn (⊤ : Opens _) C)
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ perimeterSupport (⊤ : Opens _) C)
    (hcone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    ∃ ν : EuclideanSpace ℝ (Fin (m + 1)), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, ν⟫ < 0} := by
  induction m with
  | zero =>
    exact cone_ae_eq_halfSpace_fin_one hC_meas h0 hcone
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact cone_ae_eq_halfSpace_fin_two hC_min h0 hcone
    · have hSmooth : IsSmoothMinimalCone C :=
        isSmoothMinimalCone_of_lower_dim_cone_rigidity (m := k + 1) (by omega)
          (fun _ hD_meas hD_min hD0 hD_cone ↦ ih (by omega) hD_meas hD_min hD0 hD_cone)
          hC_min h0 hcone
      obtain ⟨z₀, hz₀, hz₀0⟩ := exists_ne_zero_mem_perimeterSupport (by omega) h0
      exact hSmooth.ae_eq_halfSpace_of_flat_component (by omega) hz₀ hz₀0 fun z hz ↦
        hSmooth.smoothSecondFFNormSq_eq_zero (by omega) hm
          (connectedComponentIn_subset _ _ hz).1 (connectedComponentIn_subset _ _ hz).2

end ConeRigidityLeSix

section DeGiorgiDimSeven

/-! ### Graphical Normal Regularity, Ellipticity, and Chart Helpers -/

private lemma contDiffAt_inner_graphUpwardNormal {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (e : EuclideanSpace ℝ (Fin (n + 1))) :
    ContDiffAt ℝ 2 (fun y ↦ ⟪graphUpwardNormal u y, e⟫) x := by
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (graphAreaElement u y)⁻¹) x :=
    (contDiffAt_graphAreaElement (k := 2) (by simpa using hu)).inv (graphAreaElement_ne_zero u x)
  have hgk_cd (k : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) k
  have heq : (fun y ↦ ⟪graphUpwardNormal u y, e⟫) =
      fun y ↦ (∑ k : Fin n, (-e k.castSucc) * ((graphAreaElement u y)⁻¹ * (∇ u y) k)) +
        e (Fin.last n) * (graphAreaElement u y)⁻¹ := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, graphUpwardNormal_castSucc, graphUpwardNormal_last]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)
  rw [heq]
  exact (ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (hinv_cd.mul (hgk_cd k))).add
    (contDiffAt_const.mul hinv_cd)

private lemma invGraphMetricMatrix_toQuadraticForm' {n : ℕ}
    (p ξ : EuclideanSpace ℝ (Fin n)) :
    (invGraphMetricMatrix p).toQuadraticForm' ξ = invGraphMetricForm p ξ := by
  rw [← sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm p ξ, Matrix.toQuadraticForm'_apply,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change ξ i * (invGraphMetricMatrix p i j * ξ j) = invGraphMetricMatrix p i j * ξ i * ξ j
    ring

private lemma invGraphMetricMatrix_trace_le {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (invGraphMetricMatrix p).trace ≤ (n : ℝ) := by
  rw [Matrix.trace]
  calc ∑ i : Fin n, Matrix.diag (invGraphMetricMatrix p) i
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.diag_apply, invGraphMetricMatrix_apply, ↓reduceIte]
        have hsq : 0 ≤ p i * p i / (1 + ‖p‖ ^ 2) := by
          rw [← sq]; positivity
        linarith
    _ = (n : ℝ) := by simp

private lemma continuousOn_chart_map {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart s) : ContinuousOn c.map (ball 0 c.radius) := by
  have heq : c.map = fun y ↦ c.base + c.scale • c.rot (graphSplitCLE m (y, c.fn y)) :=
    funext fun y ↦ by rw [c.map_eq, graphSplitCLE_eq_graphImmersion]
  rw [heq]
  exact continuousOn_const.add ((c.rot.continuous.comp_continuousOn
    ((graphSplitCLE m).continuous.comp_continuousOn
      (continuousOn_id.prodMk c.contDiff.continuousOn))).const_smul c.scale)

private lemma inner_outerNormal_chart_map {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s) (c : SmoothMinimalChart s)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ ball 0 c.radius)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪outerNormal volume (⊤ : Opens _) s (c.map y), e⟫ =
      ⟪graphUpwardNormal c.fn y, c.rot.symm e⟫ := by
  rw [(c.mem_reducedBoundary_and_outerNormal hs hy).2]
  calc ⟪c.rot (graphUpwardNormal c.fn y), e⟫
      = ⟪c.rot (graphUpwardNormal c.fn y), c.rot (c.rot.symm e)⟫ := by
          rw [c.rot.apply_symm_apply]
    _ = ⟪graphUpwardNormal c.fn y, c.rot.symm e⟫ := c.rot.inner_map_map _ _

/-- The singleton `{0} ⊂ ℝ⁸` has zero 7-dimensional Euclidean Hausdorff measure. -/
private lemma hausdorffMeasureE_seven_singleton_zero :
    (μHE[7] : Measure (EuclideanSpace ℝ (Fin 8))) {(0 : EuclideanSpace ℝ (Fin 8))} = 0 := by
  let ι : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 8) := fun x ↦ (initEquivOrth 7 x : _)
  have hiso : Isometry ι := isometry_subtype_coe.comp (initEquivOrth 7).isometry
  have hmap := hiso.map_euclideanHausdorffMeasure (d := 7)
  have hvol : (μHE[7] : Measure (EuclideanSpace ℝ (Fin 7))) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ (Fin 7))
    rwa [finrank_euclideanSpace_fin] at h
  rw [hvol] at hmap
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 8)) ∈ range ι := ⟨0, by simp [ι]⟩
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 8)) ↦ μ {0}) hmap
  rw [Measure.map_apply hiso.continuous.measurable (measurableSet_singleton 0),
    Measure.restrict_apply (measurableSet_singleton 0),
    inter_eq_left.mpr (singleton_subset_iff.mpr h0_mem)] at h1
  have hpre : ι ⁻¹' {0} = {0} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, ι]
    exact ⟨fun h ↦ (initEquivOrth 7).injective (Subtype.ext (by simpa using h)),
      fun h ↦ by simp [h]⟩
  rw [hpre, measure_singleton] at h1
  exact h1.symm

/-- **Vertical cylinder case of De Giorgi's `n = 7` jump**: if a measurable global
perimeter-minimizing cone `C ⊂ ℝ⁸` with `0 ∈ perimeterSupport ⊤ C` has
`⟪outerNormal ⊤ C x, eLast 7⟫ = 0` for every `x ∈ perimeterSupport ⊤ C \ {0}`, then `C` splits
as a cylinder over a 7D minimizing cone and hence agrees a.e. with a half-space. -/
private lemma cone_ae_eq_halfSpace_fin_eight_of_vertical
    {C : Set (EuclideanSpace ℝ (Fin 8))} (hC_meas : MeasurableSet C)
    (hC_min : IsPerimeterMinimizerOn (⊤ : Opens _) C)
    (h0 : (0 : EuclideanSpace ℝ (Fin 8)) ∈ perimeterSupport (⊤ : Opens _) C)
    (hcone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C)
    (hvert : ∀ z ∈ perimeterSupport (⊤ : Opens _) C \ {0},
      ⟪outerNormal volume (⊤ : Opens _) C z, eLast 7⟫ = 0) :
    ∃ ν : EuclideanSpace ℝ (Fin 8), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin 8) | ⟪z, ν⟫ < 0} := by
  let E := EuclideanSpace ℝ (Fin 8)
  have horth : ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume (⊤ : Opens _) C)),
      ⟪eLast 7, outerNormal volume (⊤ : Opens _) C x⟫ = 0 := by
    have hdim7 : finrank ℝ E - 1 = 7 := by simp [E]
    rw [hdim7, ae_iff, Measure.restrict_apply' measurableSet_reducedBoundary_measurability]
    refine measure_mono_null (fun x ⟨hx_ne, hx_red⟩ ↦ ?_) hausdorffMeasureE_seven_singleton_zero
    by_contra hx0
    apply hx_ne
    rw [real_inner_comm]
    exact hvert x ⟨reducedBoundary_subset_perimeterSupport hx_red, hx0⟩
  have hC_inv : ∀ t : ℝ, ((· + t • eLast 7) ⁻¹' C : Set E) =ᵐ[volume] C :=
    hC_min.1.ae_eq_preimage_add_smul_of_ae_inner_outerNormal_eq_zero horth
  obtain ⟨F, hF_meas, hC_cyl⟩ :=
    exists_cylinderSet_ae_eq_of_forall_add_smul (norm_eLast 7) hC_meas.nullMeasurableSet hC_inv
  have hcyl_min : IsPerimeterMinimizerOn (⊤ : Opens E) (cylinderSet (eLast 7) (norm_eLast 7) F) :=
    hC_min.congr_ae (by simpa [Measure.restrict_univ] using hC_cyl)
  have hcyl_0 : (0 : E) ∈ perimeterSupport (⊤ : Opens E)
      (cylinderSet (eLast 7) (norm_eLast 7) F) := by
    rwa [← perimeterSupport_congr_ae (Ω := (⊤ : Opens E))
      (by simpa [Measure.restrict_univ] using hC_cyl)]
  have hcyl_cone (t : ℝ) (ht : 0 < t) :
      ((t • ·) ⁻¹' cylinderSet (eLast 7) (norm_eLast 7) F : Set E) =ᵐ[volume]
        cylinderSet (eLast 7) (norm_eLast 7) F := by
    have hqmp : QuasiMeasurePreserving (t • · : E → E) volume volume :=
      ⟨(continuous_const_smul t).measurable.aemeasurable,
        Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ by
          rw [Measure.map_apply (continuous_const_smul t).measurable hS,
            Measure.addHaar_preimage_smul volume ht.ne', hS0, mul_zero]⟩
    exact (hqmp.preimage_ae_eq hC_cyl.symm).trans ((hcone t ht).trans hC_cyl)
  have hF_min : IsPerimeterMinimizerOn (⊤ : Opens (ℝ ∙ eLast 7)ᗮ) F :=
    isPerimeterMinimizerOn_of_isPerimeterMinimizerOn_cylinderSet (norm_eLast 7)
      hF_meas.nullMeasurableSet hcyl_min
  have hF0 : (0 : (ℝ ∙ eLast 7)ᗮ) ∈ perimeterSupport (⊤ : Opens (ℝ ∙ eLast 7)ᗮ) F :=
    zero_mem_perimeterSupport_of_cylinderSet (norm_eLast 7) hF_meas.nullMeasurableSet hcyl_0
  have hF_cone (t : ℝ) (ht : 0 < t) : ((t • ·) ⁻¹' F : Set (ℝ ∙ eLast 7)ᗮ) =ᵐ[volume] F :=
    ae_eq_preimage_smul_of_cylinderSet (norm_eLast 7) (hcyl_cone t ht)
  let eOrth : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] (ℝ ∙ eLast 7)ᗮ := initEquivOrth 7
  let D : Set (EuclideanSpace ℝ (Fin 7)) := eOrth ⁻¹' F
  have hD_meas : MeasurableSet D := hF_meas.preimage eOrth.continuous.measurable
  have hD_min : IsPerimeterMinimizerOn (⊤ : Opens _) D := by
    have h := hF_min.preimage_lie eOrth eOrth.measurePreserving
    have htop : (⟨eOrth ⁻¹' (⊤ : Opens (ℝ ∙ eLast 7)ᗮ),
        (⊤ : Opens (ℝ ∙ eLast 7)ᗮ).isOpen.preimage eOrth.continuous⟩ :
        Opens (EuclideanSpace ℝ (Fin 7))) = ⊤ := by
      ext x; simp
    rwa [htop] at h
  have hD0 : (0 : EuclideanSpace ℝ (Fin 7)) ∈ perimeterSupport (⊤ : Opens _) D := by
    refine ⟨trivial, fun r hr ↦ ?_⟩
    have hemb := eOrth.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hpre1 : D ∩ ball (0 : EuclideanSpace ℝ (Fin 7)) r =
        eOrth ⁻¹' (F ∩ ball (0 : (ℝ ∙ eLast 7)ᗮ) r) := by
      ext y; simp [D, mem_ball, dist_eq_norm]
    have hpre2 : ball (0 : EuclideanSpace ℝ (Fin 7)) r \ D =
        eOrth ⁻¹' (ball (0 : (ℝ ∙ eLast 7)ᗮ) r \ F) := by
      ext y; simp [D, mem_ball, dist_eq_norm]
    rw [hpre1, hpre2, eOrth.measurePreserving.measure_preimage_emb hemb,
      eOrth.measurePreserving.measure_preimage_emb hemb]
    exact hF0.2 r hr
  have hD_cone (t : ℝ) (ht : 0 < t) : ((t • ·) ⁻¹' D : Set _) =ᵐ[volume] D := by
    have hpre : ((t • ·) ⁻¹' D : Set _) = eOrth ⁻¹' ((t • ·) ⁻¹' F) := by
      ext y; simp [D, map_smul]
    rw [hpre]
    exact eOrth.measurePreserving.quasiMeasurePreserving.preimage_ae_eq (hF_cone t ht)
  obtain ⟨w', hw', hD_ae⟩ :=
    cone_ae_eq_halfSpace_of_le_six (m := 6) le_rfl hD_meas hD_min hD0 hD_cone
  let w : (ℝ ∙ eLast 7)ᗮ := eOrth w'
  have hF_ae : F =ᵐ[volume] {y : (ℝ ∙ eLast 7)ᗮ | ⟪y, w⟫ < 0} := by
    have hF_eq : F = eOrth.symm ⁻¹' D := by ext y; simp [D]
    have hH_eq : eOrth.symm ⁻¹' {y : EuclideanSpace ℝ (Fin 7) | ⟪y, w'⟫ < 0} =
        {y : (ℝ ∙ eLast 7)ᗮ | ⟪y, w⟫ < 0} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, w]
      rw [← eOrth.inner_map_map, eOrth.apply_symm_apply]
    rw [hF_eq, ← hH_eq]
    exact eOrth.symm.measurePreserving.quasiMeasurePreserving.preimage_ae_eq hD_ae
  refine ⟨(w : E), ?_, hC_cyl.trans (cylinderSet_ae_eq_setOf_inner_lt (norm_eLast 7) hF_ae)⟩
  change ‖w‖ = 1
  rw [eOrth.norm_map, hw']

/-- Pointwise nonnegativity of `⟪outerNormal ⊤ C z, eLast 7⟫` on the regular locus from a.e.
nonnegativity on `∂*C`. -/
private lemma inner_outerNormal_eLast_nonneg_off_zero
    {C : Set (EuclideanSpace ℝ (Fin 8))} (hSmooth : IsSmoothMinimalCone C)
    (hup : ∀ᵐ x ∂(μHE[7].restrict (reducedBoundary volume (⊤ : Opens _) C)),
      0 ≤ ⟪outerNormal volume (⊤ : Opens _) C x, eLast 7⟫)
    {z : EuclideanSpace ℝ (Fin 8)}
    (hz : z ∈ perimeterSupport (⊤ : Opens _) C \ {0}) :
    0 ≤ ⟪outerNormal volume (⊤ : Opens _) C z, eLast 7⟫ := by
  let E := EuclideanSpace ℝ (Fin 8)
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hdom⟩ := hSmooth.smooth_off_zero z hz.1 hz.2
  obtain ⟨hy₀, hmap⟩ := c.map_coord_eq ⟨hz.1, hdom⟩
  set y₀ : EuclideanSpace ℝ (Fin 7) := c.coord z with hy₀_def
  have hneg₀ : ⟪graphUpwardNormal c.fn y₀, c.rot.symm (eLast 7)⟫ < 0 := by
    rw [← inner_outerNormal_chart_map hSmooth.isMinimizer.1 c hy₀, hmap]; exact hlt
  have hcont₀ : ContinuousAt (fun w ↦ ⟪graphUpwardNormal c.fn w, c.rot.symm (eLast 7)⟫) y₀ :=
    (contDiffAt_inner_graphUpwardNormal
      ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy₀)).of_le (by norm_num))
      (c.rot.symm (eLast 7))).continuousAt
  obtain ⟨δ, hδ, hδ_neg⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hcont₀.eventually (isOpen_Iio.mem_nhds hneg₀))
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_ball y₀ hy₀
  let ρ : ℝ := min δ r
  have hρ : 0 < ρ := lt_min hδ hr
  let Bρ : Set (EuclideanSpace ℝ (Fin 7)) := ball y₀ ρ
  have hBρ_sub : Bρ ⊆ ball 0 c.radius := (ball_subset_ball (min_le_right _ _)).trans hr_ball
  let U : Set E := c.openDom ∩ c.coord ⁻¹' Bρ
  have hU_open : IsOpen U :=
    c.isOpen_openDom.inter ((isOpen_ball : IsOpen Bρ).preimage c.contDiff_coord.continuous)
  have hU_null : (μHE[7].restrict (reducedBoundary volume (⊤ : Opens _) C)) U = 0 := by
    rw [Measure.restrict_apply hU_open.measurableSet]
    have hsub : U ∩ reducedBoundary volume (⊤ : Opens _) C ⊆
        {w : E | ¬ 0 ≤ ⟪outerNormal volume (⊤ : Opens _) C w, eLast 7⟫} ∩
          reducedBoundary volume (⊤ : Opens _) C := by
      rintro w ⟨⟨hw_dom, hw_B⟩, hw_red⟩
      refine ⟨not_le.mpr ?_, hw_red⟩
      obtain ⟨hy, hmapw⟩ := c.map_coord_eq ⟨reducedBoundary_subset_perimeterSupport hw_red, hw_dom⟩
      rw [← hmapw, inner_outerNormal_chart_map hSmooth.isMinimizer.1 c hy]
      have hw_ball : c.coord w ∈ ball y₀ ρ := hw_B
      exact hδ_neg (c.coord w) (ball_subset_ball (min_le_left _ _) hw_ball)
    have h0' := ae_iff.mp hup
    rw [Measure.restrict_apply' measurableSet_reducedBoundary_measurability] at h0'
    exact measure_mono_null hsub h0'
  have hU_pos : 0 < (μHE[7].restrict (reducedBoundary volume (⊤ : Opens _) C)) U := by
    have hres : (μHE[7].restrict (reducedBoundary volume (⊤ : Opens _) C)) U =
        (μHE[7].restrict (reducedBoundary volume (⊤ : Opens _) C ∩ c.openDom)) U := by
      rw [Measure.restrict_apply hU_open.measurableSet,
        Measure.restrict_apply hU_open.measurableSet]
      congr 1; ext w
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    rw [hres, c.restrict_reducedBoundary_openDom hSmooth.isMinimizer.1]
    have hmap_aem : AEMeasurable c.map
        ((volume.restrict (ball 0 c.radius)).withDensity
          fun y ↦ ENNReal.ofReal (c.scale ^ 7 * graphAreaElement c.fn y)) :=
      ((continuousOn_chart_map c).aemeasurable measurableSet_ball).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [Measure.map_apply_of_aemeasurable hmap_aem hU_open.measurableSet]
    have hsub_pre : Bρ ⊆ c.map ⁻¹' U := fun y hy ↦
      ⟨c.map_mem_openDom (hBρ_sub hy), by change c.coord (c.map y) ∈ Bρ; rwa [c.coord_map]⟩
    have hvol_pos : 0 < volume Bρ := isOpen_ball.measure_pos volume ⟨y₀, mem_ball_self hρ⟩
    have hdens_ge : ∀ y ∈ Bρ,
        ENNReal.ofReal (c.scale ^ 7) ≤
          ENNReal.ofReal (c.scale ^ 7 * graphAreaElement c.fn y) := fun y _ ↦ by
      have hge1 : 1 ≤ graphAreaElement c.fn y := by
        rw [graphAreaElement_apply]
        exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖∇ c.fn y‖])
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (pow_nonneg c.scale_pos.le 7) hge1)
    have hpos_c : 0 < ENNReal.ofReal (c.scale ^ 7) :=
      ENNReal.ofReal_pos.mpr (pow_pos c.scale_pos 7)
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (c.scale ^ 7) * volume Bρ := ENNReal.mul_pos hpos_c.ne' hvol_pos.ne'
      _ = ∫⁻ _ in Bρ, ENNReal.ofReal (c.scale ^ 7) ∂(volume.restrict (ball 0 c.radius)) := by
            rw [setLIntegral_const, Measure.restrict_apply isOpen_ball.measurableSet,
              inter_eq_left.mpr hBρ_sub]
      _ ≤ ∫⁻ y in Bρ, ENNReal.ofReal (c.scale ^ 7 * graphAreaElement c.fn y)
            ∂(volume.restrict (ball 0 c.radius)) :=
            setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall hdens_ge)
      _ = ((volume.restrict (ball 0 c.radius)).withDensity
            fun y ↦ ENNReal.ofReal (c.scale ^ 7 * graphAreaElement c.fn y)) Bρ :=
            (withDensity_apply _ isOpen_ball.measurableSet).symm
      _ ≤ ((volume.restrict (ball 0 c.radius)).withDensity
            fun y ↦ ENNReal.ofReal (c.scale ^ 7 * graphAreaElement c.fn y)) (c.map ⁻¹' U) :=
            measure_mono hsub_pre
  exact hU_pos.ne' hU_null

/-- **Strong minimum principle on a single chart ball**: if `⟪ν_{c.fn}, e⟫ ≥ 0` on `ball y₀ r`
and attains its minimum `m₀` at `y₀`, then `⟪ν_{c.fn}, e⟫ ≡ m₀` on `ball y₀ r`. -/
private lemma eqOn_const_of_isMinOn_inner_graphUpwardNormal
    {C : Set (EuclideanSpace ℝ (Fin 8))} (c : SmoothMinimalChart C)
    {y₀ : EuclideanSpace ℝ (Fin 7)} {r : ℝ} (hr : 0 < r)
    (hr_ball : ball y₀ r ⊆ ball 0 c.radius) (e : EuclideanSpace ℝ (Fin 8))
    (hnn : ∀ y ∈ ball y₀ r, 0 ≤ ⟪graphUpwardNormal c.fn y, e⟫)
    (hmin : IsMinOn (fun y ↦ ⟪graphUpwardNormal c.fn y, e⟫) (ball y₀ r) y₀) :
    ∀ y ∈ ball y₀ r, ⟪graphUpwardNormal c.fn y, e⟫ = ⟪graphUpwardNormal c.fn y₀, e⟫ := by
  let B : Set (EuclideanSpace ℝ (Fin 7)) := ball y₀ r
  let g : EuclideanSpace ℝ (Fin 7) → ℝ := fun y ↦ -⟪graphUpwardNormal c.fn y, e⟫
  have hcd_g : ∀ y ∈ B, ContDiffAt ℝ 2 g y := fun y hy ↦
    (contDiffAt_inner_graphUpwardNormal
      ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds (hr_ball hy))).of_le (by norm_num)) e).neg
  have ha_ell : ∀ y ∈ B, ∃ lam > 0, ∀ᶠ w in 𝓝 y, ∀ ξ : EuclideanSpace ℝ (Fin 7),
      lam * ‖ξ‖ ^ 2 ≤ (invGraphMetricMatrix (∇ c.fn w)).toQuadraticForm' ξ := fun y hy ↦ by
    have hyR := hr_ball hy
    have hgrad_cont : ContinuousAt (∇ c.fn) y := by
      have heq_grad : ∇ c.fn = fun w ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))).symm (fderiv ℝ c.fn w) := rfl
      rw [heq_grad]
      have hdual : ContinuousAt (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))).symm
          (fderiv ℝ c.fn y) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))).symm.continuous.continuousAt
      exact hdual.comp ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hyR)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    let M : ℝ := ‖∇ c.fn y‖ + 1
    have hltM : ‖∇ c.fn y‖ < M := by dsimp only [M]; linarith
    refine ⟨(1 + M ^ 2)⁻¹, inv_pos.mpr (by positivity), ?_⟩
    filter_upwards [hgrad_cont.norm.eventually (isOpen_Iio.mem_nhds hltM)] with w hw ξ
    rw [invGraphMetricMatrix_toQuadraticForm']
    have hden : 1 + ‖∇ c.fn w‖ ^ 2 ≤ 1 + M ^ 2 := by
      have hnn_w : 0 ≤ ‖∇ c.fn w‖ := norm_nonneg _
      nlinarith [hw]
    calc (1 + M ^ 2)⁻¹ * ‖ξ‖ ^ 2
        = ‖ξ‖ ^ 2 / (1 + M ^ 2) := by rw [div_eq_inv_mul]
      _ ≤ ‖ξ‖ ^ 2 / (1 + ‖∇ c.fn w‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ ≤ invGraphMetricForm (∇ c.fn w) ξ := (invGraphMetricForm_bounds (∇ c.fn w) ξ).1
  have htr_bd : ∀ y ∈ B, (𝓝 y).IsBoundedUnder (· ≤ ·)
      (fun w ↦ (invGraphMetricMatrix (∇ c.fn w)).trace) := fun _ _ ↦
    isBoundedUnder_of ⟨(7 : ℝ), fun w ↦ by simpa using invGraphMetricMatrix_trace_le (∇ c.fn w)⟩
  have hb_bd : ∀ y ∈ B, (𝓝 y).IsBoundedUnder (· ≤ ·)
      (fun _ : EuclideanSpace ℝ (Fin 7) ↦ ‖(0 : EuclideanSpace ℝ (Fin 7))‖) := fun _ _ ↦
    isBoundedUnder_const
  have hL_nonneg : ∀ y ∈ B, 0 ≤ ∑ i : Fin 7, ∑ j : Fin 7,
      invGraphMetricMatrix (∇ c.fn y) i j *
        fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ g y 0 := fun y hy ↦ by
    have hyR := hr_ball hy
    have hfn3 : ContDiffAt ℝ 3 c.fn y :=
      (c.contDiff.contDiffAt (isOpen_ball.mem_nhds hyR)).of_le (by norm_num)
    have hfn2 : ContDiffAt ℝ 2 c.fn y := hfn3.of_le (by norm_num)
    have hH_ev : ∀ᶠ w in 𝓝 y, graphMeanCurvature c.fn w = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hyR] with w hw
      exact c.minimal w hw
    have hpos_cd : ContDiffAt ℝ 2 (fun w ↦ ⟪graphUpwardNormal c.fn w, e⟫) y :=
      contDiffAt_inner_graphUpwardNormal hfn3 e
    rw [map_zero, add_zero]
    have hsum_eq : (∑ i : Fin 7, ∑ j : Fin 7, invGraphMetricMatrix (∇ c.fn y) i j *
          fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        -graphLaplacian c.fn (fun w ↦ ⟪graphUpwardNormal c.fn w, e⟫) y := by
      have hg_eq : g = fun w ↦ (-1 : ℝ) * ⟪graphUpwardNormal c.fn w, e⟫ :=
        funext fun w ↦ by simp [g]
      rw [graphLaplacian_eq_sum_of_minimal hfn2 hpos_cd (c.minimal y hyR),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← graphHessianMatrix_apply, hg_eq, graphHessianMatrix_const_mul hpos_cd (-1) i j]
      ring
    have hjac := graphLaplacian_inner_graphUpwardNormal hfn3 hH_ev e
    rw [hsum_eq, show -graphLaplacian c.fn (fun w ↦ ⟪graphUpwardNormal c.fn w, e⟫) y =
        graphSecondFFNormSq c.fn y * ⟪graphUpwardNormal c.fn y, e⟫ by linarith]
    exact mul_nonneg (graphSecondFFNormSq_nonneg hfn2) (hnn y hy)
  have hmax_g : IsMaxOn g B y₀ := fun y hy ↦ neg_le_neg (hmin hy)
  have hconst := TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    isOpen_ball (mem_ball_self hr) (convex_ball y₀ r).isPreconnected hcd_g ha_ell
    htr_bd hb_bd hL_nonneg hmax_g
  intro y hy
  have hgy := hconst hy
  dsimp only [const_apply, g] at hgy
  linarith

private lemma continuousAt_inner_graphUpwardNormal_chart
    {C : Set (EuclideanSpace ℝ (Fin 8))} (c : SmoothMinimalChart C)
    {y : EuclideanSpace ℝ (Fin 7)} (hy : y ∈ ball 0 c.radius) :
    ContinuousAt (fun w ↦ ⟪graphUpwardNormal c.fn w, c.rot.symm (eLast 7)⟫) y :=
  (contDiffAt_inner_graphUpwardNormal
    ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num))
    (c.rot.symm (eLast 7))).continuousAt

private lemma exists_chart_ball_subset_connectedComponentIn_fin_eight
    {C : Set (EuclideanSpace ℝ (Fin 8))} (hSmooth : IsSmoothMinimalCone C)
    {z : EuclideanSpace ℝ (Fin 8)} (hz : z ∈ perimeterSupport (⊤ : Opens _) C \ {0}) :
    ∃ (c : SmoothMinimalChart C) (r : ℝ), 0 < r ∧ ball (c.coord z) r ⊆ ball 0 c.radius ∧
      z ∈ c.openDom ∧ c.map (c.coord z) = z ∧
      (∀ y ∈ ball (c.coord z) r, c.map y ≠ 0) ∧
      (c.map '' ball (c.coord z) r ⊆
        connectedComponentIn (perimeterSupport (⊤ : Opens _) C \ {0}) z) := by
  obtain ⟨c, hdom⟩ := hSmooth.smooth_off_zero z hz.1 hz.2
  obtain ⟨hy, hmap⟩ := c.map_coord_eq ⟨hz.1, hdom⟩
  have hopen : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 7)) c.radius ∩
      c.map ⁻¹' ({(0 : EuclideanSpace ℝ (Fin 8))}ᶜ)) :=
    (continuousOn_chart_map c).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hmem0 : c.coord z ∈ ball (0 : EuclideanSpace ℝ (Fin 7)) c.radius ∩
      c.map ⁻¹' ({(0 : EuclideanSpace ℝ (Fin 8))}ᶜ) :=
    ⟨hy, show c.map (c.coord z) ≠ 0 by rw [hmap]; exact hz.2⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen (c.coord z) hmem0
  have hr_ball : ball (c.coord z) r ⊆ ball 0 c.radius := fun y hy' ↦ (hr_sub hy').1
  have hr_ne0 : ∀ y ∈ ball (c.coord z) r, c.map y ≠ 0 := fun y hy' ↦ (hr_sub hy').2
  have hsub_Sset : c.map '' ball (c.coord z) r ⊆ perimeterSupport (⊤ : Opens _) C \ {0} := by
    rintro _ ⟨y, hy', rfl⟩
    exact ⟨reducedBoundary_subset_perimeterSupport
      (c.mem_reducedBoundary_and_outerNormal hSmooth.isMinimizer.1 (hr_ball hy')).1, hr_ne0 y hy'⟩
  have himg_conn : IsPreconnected (c.map '' ball (c.coord z) r) :=
    (convex_ball (c.coord z) r).isPreconnected.image _ ((continuousOn_chart_map c).mono hr_ball)
  have hz_img : z ∈ c.map '' ball (c.coord z) r := ⟨c.coord z, mem_ball_self hr, hmap⟩
  exact ⟨c, r, hr, hr_ball, hdom, hmap, hr_ne0,
    himg_conn.subset_connectedComponentIn hz_img hsub_Sset⟩

private lemma continuousOn_inner_outerNormal_eLast_fin_eight
    {C : Set (EuclideanSpace ℝ (Fin (7 + 1)))} (hSmooth : IsSmoothMinimalCone C) :
    ContinuousOn (fun z ↦ ⟪outerNormal volume (⊤ : Opens _) C z, eLast 7⟫)
      (perimeterSupport (⊤ : Opens _) C \ {0}) := fun z hz ↦ by
  obtain ⟨c, r, hr, hr_ball, hdom, _, _, _⟩ :=
    exists_chart_ball_subset_connectedComponentIn_fin_eight hSmooth hz
  let B : Set (EuclideanSpace ℝ (Fin 7)) := ball (c.coord z) r
  let U : Set (EuclideanSpace ℝ (Fin (7 + 1))) := c.openDom ∩ c.coord ⁻¹' B
  have hU_open : IsOpen U :=
    c.isOpen_openDom.inter ((isOpen_ball : IsOpen B).preimage c.contDiff_coord.continuous)
  have hzU : z ∈ U := ⟨hdom, (mem_ball_self hr : c.coord z ∈ B)⟩
  have hcomp_cont : ContinuousAt
      (fun w ↦ ⟪graphUpwardNormal c.fn (c.coord w), c.rot.symm (eLast 7)⟫) z :=
    (continuousAt_inner_graphUpwardNormal_chart c (hr_ball (mem_ball_self hr))).comp
      c.contDiff_coord.continuous.continuousAt
  have hev : (fun w ↦ ⟪outerNormal volume (⊤ : Opens _) C w, eLast 7⟫) =ᶠ[
      𝓝[perimeterSupport (⊤ : Opens _) C \ {0}] z]
      (fun w ↦ ⟪graphUpwardNormal c.fn (c.coord w), c.rot.symm (eLast 7)⟫) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hzU), self_mem_nhdsWithin] with w hwU hwS
    obtain ⟨hyw, hmapw⟩ := c.map_coord_eq ⟨hwS.1, hwU.1⟩
    calc ⟪outerNormal volume (⊤ : Opens _) C w, eLast 7⟫
        = ⟪outerNormal volume (⊤ : Opens _) C (c.map (c.coord w)), eLast 7⟫ := by rw [hmapw]
      _ = ⟪graphUpwardNormal c.fn (c.coord w), c.rot.symm (eLast 7)⟫ :=
          inner_outerNormal_chart_map hSmooth.isMinimizer.1 c hyw (eLast 7)
  exact (hcomp_cont.continuousWithinAt
    (s := perimeterSupport (⊤ : Opens _) C \ {0})).congr_of_eventuallyEq_of_mem hev hz

/-- **De Giorgi's `n = 7` upward-normal cone rigidity**: a measurable global perimeter-minimizing
cone `C ⊂ ℝ⁸` with `0 ∈ perimeterSupport ⊤ C` and `0 ≤ ⟪outerNormal ⊤ C x, eLast 7⟫` for
`μHE[7]`-a.e. `x ∈ ∂*C` agrees a.e. with a half-space. -/
theorem cone_ae_eq_halfSpace_fin_eight_of_upwardNormal
    {C : Set (EuclideanSpace ℝ (Fin 8))} (hC_meas : MeasurableSet C)
    (hC_min : IsPerimeterMinimizerOn (⊤ : Opens _) C)
    (h0 : (0 : EuclideanSpace ℝ (Fin 8)) ∈ perimeterSupport (⊤ : Opens _) C)
    (hcone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C)
    (hup : ∀ᵐ x ∂(μHE[7].restrict (reducedBoundary volume (⊤ : Opens _) C)),
      0 ≤ ⟪outerNormal volume (⊤ : Opens _) C x, eLast 7⟫) :
    ∃ ν : EuclideanSpace ℝ (Fin 8), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin 8) | ⟪z, ν⟫ < 0} := by
  let E := EuclideanSpace ℝ (Fin 8)
  have hSmooth : IsSmoothMinimalCone C :=
    isSmoothMinimalCone_of_lower_dim_cone_rigidity (m := 7) (by omega)
      (fun _ hD_meas hD_min hD0 hD_cone ↦ cone_ae_eq_halfSpace_of_le_six (m := 6) le_rfl
        hD_meas hD_min hD0 hD_cone)
      hC_min h0 hcone
  let Sset : Set E := perimeterSupport (⊤ : Opens _) C \ {0}
  let v : E → ℝ := fun z ↦ ⟪outerNormal volume (⊤ : Opens _) C z, eLast 7⟫
  have hv_nonneg : ∀ z ∈ Sset, 0 ≤ v z := fun z hz ↦
    inner_outerNormal_eLast_nonneg_off_zero hSmooth hup hz
  by_cases hzero : ∀ z ∈ Sset, v z = 0
  · exact cone_ae_eq_halfSpace_fin_eight_of_vertical hC_meas hC_min h0 hcone hzero
  · push Not at hzero
    obtain ⟨z₀, hz₀, hz₀_ne⟩ := hzero
    have hz₀_pos : 0 < v z₀ := lt_of_le_of_ne (hv_nonneg z₀ hz₀) (Ne.symm hz₀_ne)
    let S₀ : Set E := connectedComponentIn Sset z₀
    have hz₀_S₀ : z₀ ∈ S₀ := mem_connectedComponentIn hz₀
    have hS₀_conn : IsConnected S₀ := isConnected_connectedComponentIn_iff.mpr hz₀
    have hS₀_sub : S₀ ⊆ Sset := connectedComponentIn_subset Sset z₀
    have hv_cont : ContinuousOn v Sset := continuousOn_inner_outerNormal_eLast_fin_eight hSmooth
    have hray_mem {z : E} (hz : z ∈ S₀) {t : ℝ} (ht : 0 < t) : t • z ∈ S₀ := by
      have hzS := hS₀_sub hz
      have himg_sub : (fun s : ℝ ↦ s • z) '' Ioi 0 ⊆ Sset := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨(hSmooth.smul_mem_perimeterSupport hs).mpr hzS.1, smul_ne_zero hs.ne' hzS.2⟩
      have himg_conn : IsPreconnected ((fun s : ℝ ↦ s • z) '' Ioi 0) :=
        isPreconnected_Ioi.image _ (continuous_id.smul continuous_const).continuousOn
      have hz_img : z ∈ (fun s : ℝ ↦ s • z) '' Ioi 0 := ⟨1, one_pos, one_smul ℝ z⟩
      have hsub := himg_conn.subset_connectedComponentIn hz_img himg_sub
      rw [← connectedComponentIn_eq hz] at hsub
      exact hsub ⟨t, ht, rfl⟩
    have hS₀_closed_in_Sset : ∀ z ∈ Sset, z ∈ closure S₀ → z ∈ S₀ := fun z hz hz_cl ↦ by
      obtain ⟨c, r, hr, _, hdom, _, _, hsub_comp⟩ :=
        exists_chart_ball_subset_connectedComponentIn_fin_eight hSmooth hz
      let B : Set (EuclideanSpace ℝ (Fin 7)) := ball (c.coord z) r
      let U : Set E := c.openDom ∩ c.coord ⁻¹' B
      have hU_open : IsOpen U :=
        c.isOpen_openDom.inter ((isOpen_ball : IsOpen B).preimage c.contDiff_coord.continuous)
      have hzU : z ∈ U := ⟨hdom, (mem_ball_self hr : c.coord z ∈ B)⟩
      obtain ⟨w, hwU, hw_S₀⟩ := mem_closure_iff.mp hz_cl U hU_open hzU
      have hwS := hS₀_sub hw_S₀
      obtain ⟨_, hmapw⟩ := c.map_coord_eq ⟨hwS.1, hwU.1⟩
      have hw_comp : w ∈ connectedComponentIn Sset z := hsub_comp ⟨c.coord w, hwU.2, hmapw⟩
      have hcomp_eq : connectedComponentIn Sset z = S₀ :=
        (connectedComponentIn_eq hw_comp).trans (connectedComponentIn_eq hw_S₀).symm
      exact hcomp_eq ▸ mem_connectedComponentIn hz
    have hK_closed : IsClosed (S₀ ∩ sphere (0 : E) 1) := by
      rw [← closure_subset_iff_isClosed]
      intro z hz_cl
      have hz_supp : z ∈ perimeterSupport (⊤ : Opens _) C :=
        (isClosed_perimeterSupport_top C).closure_subset
          (closure_mono (inter_subset_left.trans (hS₀_sub.trans sdiff_subset)) hz_cl)
      have hz_sph : z ∈ sphere (0 : E) 1 :=
        isClosed_sphere.closure_subset (closure_mono inter_subset_right hz_cl)
      have hz0 : z ≠ 0 := by
        intro h0'; rw [h0', mem_sphere_zero_iff_norm, norm_zero] at hz_sph; norm_num at hz_sph
      exact ⟨hS₀_closed_in_Sset z ⟨hz_supp, hz0⟩ (closure_mono inter_subset_left hz_cl), hz_sph⟩
    have hK_cpt : IsCompact (S₀ ∩ sphere (0 : E) 1) :=
      (isCompact_sphere (0 : E) 1).of_isClosed_subset hK_closed inter_subset_right
    have hK_ne : (S₀ ∩ sphere (0 : E) 1).Nonempty := by
      have hzn : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀.2
      exact ⟨‖z₀‖⁻¹ • z₀, hray_mem hz₀_S₀ (inv_pos.mpr hzn), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
          inv_mul_cancel₀ hzn.ne']⟩
    obtain ⟨z₁, hz₁_K, hz₁_min⟩ :=
      hK_cpt.exists_isMinOn hK_ne (hv_cont.mono (inter_subset_left.trans hS₀_sub))
    let m₀ : ℝ := v z₁
    have hm₀_le : ∀ z ∈ S₀, m₀ ≤ v z := fun z hz ↦ by
      have hzS := hS₀_sub hz
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzS.2
      have hunit_mem : ‖z‖⁻¹ • z ∈ S₀ ∩ sphere (0 : E) 1 :=
        ⟨hray_mem hz (inv_pos.mpr hzn), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
            inv_mul_cancel₀ hzn.ne']⟩
      have hle : m₀ ≤ v (‖z‖⁻¹ • z) := hz₁_min hunit_mem
      have hscale : v (‖z‖⁻¹ • z) = v z := by
        dsimp only [v]
        rw [hSmooth.outerNormal_smul (inv_pos.mpr hzn)
          (hSmooth.mem_reducedBoundary_of_mem_perimeterSupport hzS.1 hzS.2)]
      rwa [hscale] at hle
    let A : Set E := {z ∈ S₀ | v z = m₀}
    have hA_open : ∀ z ∈ A, ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ∩ S₀ ⊆ A := fun z ⟨hz_S₀, hzv⟩ ↦ by
      obtain ⟨c, r, hr, hr_ball, hdom, hmap, _, hsub_comp⟩ :=
        exists_chart_ball_subset_connectedComponentIn_fin_eight hSmooth (hS₀_sub hz_S₀)
      have hcomp_eq : connectedComponentIn Sset z = S₀ := (connectedComponentIn_eq hz_S₀).symm
      let B : Set (EuclideanSpace ℝ (Fin 7)) := ball (c.coord z) r
      let U : Set E := c.openDom ∩ c.coord ⁻¹' B
      have hU_open : IsOpen U :=
        c.isOpen_openDom.inter ((isOpen_ball : IsOpen B).preimage c.contDiff_coord.continuous)
      have hconst := eqOn_const_of_isMinOn_inner_graphUpwardNormal c hr hr_ball
        (c.rot.symm (eLast 7))
        (fun y hy ↦ by
          rw [← inner_outerNormal_chart_map hC_min.1 c (hr_ball hy)]
          exact hv_nonneg (c.map y) (hS₀_sub (hcomp_eq ▸ hsub_comp ⟨y, hy, rfl⟩)))
        (fun y hy ↦ by
          change ⟪graphUpwardNormal c.fn (c.coord z), c.rot.symm (eLast 7)⟫ ≤
            ⟪graphUpwardNormal c.fn y, c.rot.symm (eLast 7)⟫
          rw [← inner_outerNormal_chart_map hC_min.1 c (hr_ball hy),
            ← inner_outerNormal_chart_map hC_min.1 c (hr_ball (mem_ball_self hr)), hmap]
          change v z ≤ v (c.map y)
          rw [hzv]
          exact hm₀_le (c.map y) (hcomp_eq ▸ hsub_comp ⟨y, hy, rfl⟩))
      refine ⟨U, hU_open, ⟨hdom, (mem_ball_self hr : c.coord z ∈ B)⟩,
        fun w ⟨hwU, hw_S₀⟩ ↦ ⟨hw_S₀, ?_⟩⟩
      obtain ⟨hyw, hmapw⟩ := c.map_coord_eq ⟨(hS₀_sub hw_S₀).1, hwU.1⟩
      have heq_v := hconst (c.coord w) hwU.2
      rw [← inner_outerNormal_chart_map hC_min.1 c hyw, hmapw,
        ← inner_outerNormal_chart_map hC_min.1 c (hr_ball (mem_ball_self hr)), hmap] at heq_v
      exact heq_v.trans hzv
    have hAc_open : ∀ z ∈ S₀ \ A, ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ∩ S₀ ⊆ S₀ \ A :=
      fun z ⟨hz_S₀, hzv_ne⟩ ↦ by
        have hzv_gt : m₀ < v z :=
          lt_of_le_of_ne (hm₀_le z hz_S₀) (Ne.symm fun h ↦ hzv_ne ⟨hz_S₀, h⟩)
        obtain ⟨c, r, hr, hr_ball, hdom, hmap, _, _⟩ :=
          exists_chart_ball_subset_connectedComponentIn_fin_eight hSmooth (hS₀_sub hz_S₀)
        have hgt₀ : m₀ < ⟪graphUpwardNormal c.fn (c.coord z), c.rot.symm (eLast 7)⟫ := by
          rw [← inner_outerNormal_chart_map hC_min.1 c (hr_ball (mem_ball_self hr)), hmap]
          exact hzv_gt
        have hev_gt : ∀ᶠ y in 𝓝 (c.coord z),
            m₀ < ⟪graphUpwardNormal c.fn y, c.rot.symm (eLast 7)⟫ :=
          (continuousAt_inner_graphUpwardNormal_chart c
            (hr_ball (mem_ball_self hr))).eventually (isOpen_Ioi.mem_nhds hgt₀)
        obtain ⟨δ, hδ, hδ_gt⟩ := Metric.eventually_nhds_iff_ball.mp hev_gt
        let B : Set (EuclideanSpace ℝ (Fin 7)) := ball (c.coord z) (min δ r)
        let U : Set E := c.openDom ∩ c.coord ⁻¹' B
        have hU_open : IsOpen U :=
          c.isOpen_openDom.inter ((isOpen_ball : IsOpen B).preimage c.contDiff_coord.continuous)
        refine ⟨U, hU_open, ⟨hdom, (mem_ball_self (lt_min hδ hr) : c.coord z ∈ B)⟩,
          fun w ⟨hwU, hw_S₀⟩ ↦ ⟨hw_S₀, fun hmemA ↦ ?_⟩⟩
        obtain ⟨hyw, hmapw⟩ := c.map_coord_eq ⟨(hS₀_sub hw_S₀).1, hwU.1⟩
        have hw_ball : c.coord w ∈ ball (c.coord z) (min δ r) := hwU.2
        have hgtw : m₀ < v w := by
          change m₀ < ⟪outerNormal volume (⊤ : Opens _) C w, eLast 7⟫
          rw [← hmapw, inner_outerNormal_chart_map hC_min.1 c hyw]
          exact hδ_gt (c.coord w) (ball_subset_ball (min_le_left _ _) hw_ball)
        linarith [hmemA.2]
    have hA_eq : ∀ z ∈ S₀, v z = m₀ := fun z hz_S₀ ↦ by
      by_contra hne
      have hz_Ac : z ∈ S₀ \ A := ⟨hz_S₀, fun hA ↦ hne hA.2⟩
      let W₁ : Set E := ⋃ x : A, (hA_open x.1 x.2).choose
      let W₂ : Set E := ⋃ x : ↥(S₀ \ A), (hAc_open x.1 x.2).choose
      have hW₁_open : IsOpen W₁ := isOpen_iUnion fun x ↦ (hA_open x.1 x.2).choose_spec.1
      have hW₂_open : IsOpen W₂ := isOpen_iUnion fun x ↦ (hAc_open x.1 x.2).choose_spec.1
      have hS₀_cov : S₀ ⊆ W₁ ∪ W₂ := fun w hw ↦ by
        by_cases hwA : w ∈ A
        · exact Or.inl (mem_iUnion.mpr ⟨⟨w, hwA⟩, (hA_open w hwA).choose_spec.2.1⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨w, ⟨hw, hwA⟩⟩, (hAc_open w ⟨hw, hwA⟩).choose_spec.2.1⟩)
      have hne1 : (S₀ ∩ W₁).Nonempty :=
        ⟨z₁, hz₁_K.1, mem_iUnion.mpr ⟨⟨z₁, ⟨hz₁_K.1, rfl⟩⟩,
          (hA_open z₁ ⟨hz₁_K.1, rfl⟩).choose_spec.2.1⟩⟩
      have hne2 : (S₀ ∩ W₂).Nonempty :=
        ⟨z, hz_S₀, mem_iUnion.mpr ⟨⟨z, hz_Ac⟩, (hAc_open z hz_Ac).choose_spec.2.1⟩⟩
      obtain ⟨w, hw_S₀, hw₁, hw₂⟩ :=
        hS₀_conn.isPreconnected W₁ W₂ hW₁_open hW₂_open hS₀_cov hne1 hne2
      obtain ⟨x₁, hx₁⟩ := mem_iUnion.mp hw₁
      obtain ⟨x₂, hx₂⟩ := mem_iUnion.mp hw₂
      have hwA : w ∈ A := (hA_open x₁.1 x₁.2).choose_spec.2.2 ⟨hx₁, hw_S₀⟩
      have hwAc : w ∈ S₀ \ A := (hAc_open x₂.1 x₂.2).choose_spec.2.2 ⟨hx₂, hw_S₀⟩
      exact hwAc.2 hwA
    have hm₀_pos : 0 < m₀ := by
      have := hA_eq z₀ hz₀_S₀
      linarith
    have hflat : ∀ z ∈ S₀, smoothSecondFFNormSq C z = 0 := fun z hz_S₀ ↦ by
      obtain ⟨c, r, hr, hr_ball, _, hmap, _, hsub_comp⟩ :=
        exists_chart_ball_subset_connectedComponentIn_fin_eight hSmooth (hS₀_sub hz_S₀)
      have hcomp_eq : connectedComponentIn Sset z = S₀ := (connectedComponentIn_eq hz_S₀).symm
      set y₀ := c.coord z
      have hy₀ : y₀ ∈ ball 0 c.radius := hr_ball (mem_ball_self hr)
      have hfn3 : ContDiffAt ℝ 3 c.fn y₀ :=
        (c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy₀)).of_le (by norm_num)
      have hfn2 : ContDiffAt ℝ 2 c.fn y₀ := hfn3.of_le (by norm_num)
      have hH_ev : ∀ᶠ y in 𝓝 y₀, graphMeanCurvature c.fn y = 0 := by
        filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy
        exact c.minimal y hy
      have hev_const : (fun y ↦ ⟪graphUpwardNormal c.fn y, c.rot.symm (eLast 7)⟫) =ᶠ[𝓝 y₀]
          fun _ ↦ m₀ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
        rw [← inner_outerNormal_chart_map hC_min.1 c (hr_ball hy)]
        exact hA_eq (c.map y) (hcomp_eq ▸ hsub_comp ⟨y, hy, rfl⟩)
      have hlap0 : graphLaplacian c.fn
          (fun y ↦ ⟪graphUpwardNormal c.fn y, c.rot.symm (eLast 7)⟫) y₀ = 0 := by
        rw [graphLaplacian_eq_sum_of_minimal hfn2
          (contDiffAt_inner_graphUpwardNormal hfn3 (c.rot.symm (eLast 7))) (c.minimal y₀ hy₀)]
        have hfd_ev : fderiv ℝ (fun y ↦ ⟪graphUpwardNormal c.fn y, c.rot.symm (eLast 7)⟫) =ᶠ[𝓝 y₀]
            fun _ ↦ 0 := by
          filter_upwards [hev_const.eventuallyEq_nhds] with y hy
          rw [hy.fderiv_eq, fderiv_const_apply]
        have hhess0 (i j : Fin 7) : graphHessianMatrix
            (fun y ↦ ⟪graphUpwardNormal c.fn y, c.rot.symm (eLast 7)⟫) y₀ i j = 0 := by
          rw [graphHessianMatrix_apply, hfd_ev.fderiv_eq, fderiv_const_apply]; simp
        simp [hhess0]
      have hjac := graphLaplacian_inner_graphUpwardNormal hfn3 hH_ev (c.rot.symm (eLast 7))
      rw [hlap0, zero_add, ← inner_outerNormal_chart_map hC_min.1 c hy₀, hmap] at hjac
      have hval : ⟪outerNormal volume (⊤ : Opens _) C z, eLast 7⟫ = m₀ := hA_eq z hz_S₀
      rw [hval] at hjac
      have hA0 : graphSecondFFNormSq c.fn y₀ = 0 :=
        (mul_eq_zero.mp hjac).resolve_right hm₀_pos.ne'
      rw [← hmap, smoothSecondFFNormSq_chart_map hC_min.1 c hy₀, hA0, mul_zero]
    exact hSmooth.ae_eq_halfSpace_of_flat_component (m := 7) (by omega) hz₀.1 hz₀.2 hflat

end DeGiorgiDimSeven

section HigherDimBernsteinProof

/-- **standard Lean axioms Higher-Dimensional Bernstein Theorem (`n ≤ 7`)**: every entire `C²`
minimal graph
`u : ℝⁿ → ℝ` (`H_u ≡ 0`) with `n ≤ 7` is globally affine. -/
theorem simons_bernstein_minimal_graph_proof {n : ℕ} (hn : n ≤ 7)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) :
    IsAffineGraphFun u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact isAffineGraphFun_fin_zero u
  · let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - u 0
    have hu₀_cd : ContDiff ℝ 2 u₀ := hu.sub contDiff_const
    have hu₀_1 : ContDiff ℝ 1 u₀ := hu₀_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hu₀_grad (x : EuclideanSpace ℝ (Fin n)) : ∇ u₀ x = ∇ u x := by
      ext i; rw [gradient_euclidean_apply, gradient_euclidean_apply,
        (((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
          one_ne_zero x).hasFDerivAt.sub_const (u 0)).fderiv]
    have hu₀_H (x : EuclideanSpace ℝ (Fin n)) : graphMeanCurvature u₀ x = 0 := by
      rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu₀_cd.contDiffAt, ← hH x,
        graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu.contDiffAt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun y ↦ (∇ u₀ y) i / graphAreaElement u₀ y) =
        fun y ↦ (∇ u y) i / graphAreaElement u y from funext fun y ↦ by
          simp [graphAreaElement_apply, hu₀_grad]]
    have hE_min := isPerimeterMinimizerOn_graphSubgraph hu₀_cd hu₀_H
    have hE0 := zero_mem_perimeterSupport_graphSubgraph hu₀_1.continuous (sub_self (u 0))
    have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨C, hC_meas, hC_min, hC0, hC_ratio, hC_cone, φ, _, hφ_lim⟩ :=
      exists_blowdownCone_of_mem_perimeterSupport hdim hE_min hE0
    have hratio : ∀ ρ > 0, varifoldVolumeRatio n (perimeterVarifold ⊤ C) 0 ρ =
        ⨆ r > 0, varifoldVolumeRatio n
          (perimeterVarifold ⊤ (graphSubgraph (fun x ↦ u x - u 0))) 0 r := by
      simpa [finrank_euclideanSpace_fin] using hC_ratio
    rcases Nat.lt_or_eq_of_le hn with hn6 | rfl
    · obtain ⟨ν₀, hν₀, hC_ae⟩ :=
        cone_ae_eq_halfSpace_of_le_six (by omega) hC_meas hC_min hC0 hC_cone
      exact isAffineGraphFun_of_blowdown_halfSpace hu hH hratio hν₀ hC_ae
    · have hup := ae_inner_outerNormal_eLast_nonneg_of_tendsto_graphSubgraph hu₀_1
        (rseq := fun j ↦ (φ j : ℝ) + 1) (fun j ↦ by positivity) hC_min.1 hφ_lim
      obtain ⟨ν₀, hν₀, hC_ae⟩ :=
        cone_ae_eq_halfSpace_fin_eight_of_upwardNormal hC_meas hC_min hC0 hC_cone hup
      exact isAffineGraphFun_of_blowdown_halfSpace hu hH hratio hν₀ hC_ae

end HigherDimBernsteinProof

end TauCeti
