module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalLinearSolver

import PaperLib.Analysis.Calculus.CompactSupportLipschitz
import PaperLib.Analysis.PDE.ParabolicHolderCommutator
import PaperLib.Analysis.ParabolicCauchyRegularity.GlobalSchauder
import PaperLib.Analysis.ParabolicCauchyRegularity.InteriorSmoothing.Smoothing
import PaperLib.Analysis.ParabolicCauchyRegularity.TemporalCutoff

/-!
# Global Atlas Schauder Estimate and Universal Interior Nonlinear Smoothing

Horizon-independent global parabolic Schauder estimates and universal interior-in-time nonlinear
smoothing on the smooth cylinder `Ω × ℝ` via Fermi boundary charts and even reflection.

## Main declarations

* `TauCeti.PDE.exists_atlasPiece_op_bound`: slab-independent `HolderSpace (1 / 2)` bounds for the
  global chart operators acting on `atlasInterior u` and `atlasBoundary m u`.
* `TauCeti.PDE.exists_global_atlas_schauder`: horizon-independent global parabolic Schauder
  estimate `‖u‖ ≤ C_s * (‖g‖ + ‖u.spatialTrace a‖ + ‖valueL u‖)` for canonical Neumann solutions.
* `TauCeti.PDE.exists_interior_nonlinear_atlas_smoothing`: universal interior-in-time
  `ParabolicC2HolderSpace` bound `‖restrictL [t₀ + 1, t₁] u‖ ≤ C_univ` independent of `t₀, t₁`,
  `u`, and `u.spatialTrace t₀`.
-/

public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity PaperLib.Analysis.PDE
open PaperLib.Analysis.Calculus
open scoped NNReal ContDiff BoundedContinuousFunction Laplacian

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity

/-! ### Exact global pullback PDE identities for atlas pieces -/

section AtlasPullbackPDE

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

private lemma hLip_to (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) :
    let h := exists_isBoundedC2Lip_cylToFunExt (by omega) A m
    IsBoundedC2Lip (cylToFunExt A m) h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose := by
  let h := exists_isBoundedC2Lip_cylToFunExt (by omega) A m
  exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma exists_crossSupport_holder (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ},
      ∃ h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p, h p = φ (cylCrossProj (p : ParabolicSpaceTime _).space)) ∧ ‖h‖ ≤ C := by
  obtain ⟨M, L, hM_nn, hM, hL⟩ := exists_bounded_lip_of_contDiff1_compactSupport hφ hsupp
  refine ⟨M + max (L : ℝ) (2 * M), by linarith [le_max_right (L : ℝ) (2 * M)], fun {a b} ↦ ?_⟩
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin n), ‖(φ ∘ cylCrossProj) x‖ ≤ M :=
    fun x ↦ hM (cylCrossProj x)
  have hlip : LipschitzWith L (φ ∘ cylCrossProj (n := n)) := by
    simpa using hL.comp (lipschitzWith_cylCrossProj hn)
  exact ⟨slabHolderOfBoundedLip hα hM_nn hbdd hlip,
    fun p ↦ slabHolderOfBoundedLip_apply hα hM_nn hbdd hlip p,
    norm_slabHolderOfBoundedLip_le hα hM_nn hbdd hlip⟩

private lemma exists_cylToFunExt_jacobian_holder (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) (i j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ},
      ∃ J : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p, J p = fderiv ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space
          (EuclideanSpace.single i 1) j) ∧
        ‖J‖ ≤ C := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hcd_to : ContDiff ℝ ∞ (toFunExt A m) := contDiff_toFunExt A m
  have hfd_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (cylToFunExt A m) w (EuclideanSpace.single i 1) j =
        if hj : j.1 = 0 then (if i.1 = 0 then 1 else 0)
        else if hi : i.1 = 0 then 0
        else fderiv ℝ (toFunExt A m) (cylCrossProj w)
          (EuclideanSpace.single ⟨i.1 - 1, by omega⟩ 1) ⟨j.1 - 1, by omega⟩ := fun w ↦ by
    have hcomp : cylToFunExt A m = fun y ↦
        cylInsertLeftCLM hn0 (toFunExt A m (bhmCrossProjCLM hn0 y)) +
          cylInsertRightCLM hn0 (axialCoordCLM hn0 y) := by
      funext y; ext r
      rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 (cylToFunExt A m y),
        cylCrossProj_cylToFunExt (hn := hn0), axialCoord_cylToFunExt (hn := hn0)]
      by_cases hr : r.1 = 0 <;> simp [hr, PiLp.add_apply, cylInsertLeftCLM_apply,
        cylInsertRightCLM_apply, bhmCrossProjCLM_apply, axialCoordCLM_apply,
        cylCoordInsert_def, hn0]
    have hd1 : HasFDerivAt (fun y ↦ cylInsertLeftCLM hn0 (toFunExt A m (bhmCrossProjCLM hn0 y)))
        ((cylInsertLeftCLM hn0).comp
          ((fderiv ℝ (toFunExt A m) (bhmCrossProjCLM hn0 w)).comp (bhmCrossProjCLM hn0))) w :=
      (cylInsertLeftCLM hn0).hasFDerivAt.comp w
        (((hcd_to.differentiable (by simp) (bhmCrossProjCLM hn0 w)).hasFDerivAt).comp w
          (bhmCrossProjCLM hn0).hasFDerivAt)
    have hd2 : HasFDerivAt (fun y ↦ cylInsertRightCLM hn0 (axialCoordCLM hn0 y))
        ((cylInsertRightCLM hn0).comp (axialCoordCLM hn0)) w :=
      (cylInsertRightCLM hn0).hasFDerivAt.comp w (axialCoordCLM hn0).hasFDerivAt
    have hfd := (hd1.fun_add hd2).fderiv
    rw [← hcomp] at hfd; rw [hfd]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      cylInsertLeftCLM_apply, cylInsertRightCLM_apply, bhmCrossProjCLM_apply, axialCoordCLM_apply,
      PiLp.add_apply]
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hn0⟩ := Fin.ext hj; subst hj0
      simp only [↓reduceDIte, cylCoordInsert_def, hn0, zero_add]
      rw [axialCoord_def]
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi; subst hi0; simp [EuclideanSpace.single, hn0.ne']
      · have hi0 : i ≠ ⟨0, hn0⟩ := fun h ↦ hi (congrArg Fin.val h)
        simp [hi, EuclideanSpace.single, hi0.symm]
    · simp only [hj, ↓reduceDIte, cylCoordInsert_def, hn0, PiLp.zero_apply, add_zero]
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi; subst hi0
        have hcp0 : cylCrossProj (EuclideanSpace.single (⟨0, hn0⟩ : Fin n) (1 : ℝ)) = 0 := by
          ext r; simp [cylCrossProj_def, hn0, EuclideanSpace.single]
        simp [hcp0]
      · simp only [hi, ↓reduceDIte]
        have hcp : cylCrossProj (EuclideanSpace.single i (1 : ℝ)) =
            EuclideanSpace.single ⟨i.1 - 1, by omega⟩ (1 : ℝ) := by
          ext r
          have hiff : (⟨r.1 + 1, by omega⟩ : Fin n) = i ↔ r = ⟨i.1 - 1, by omega⟩ := by
            constructor <;> intro h <;> ext <;> have := congrArg Fin.val h <;> dsimp at this ⊢ <;>
              omega
          rw [show cylCrossProj (EuclideanSpace.single i (1 : ℝ)) r =
              (EuclideanSpace.single i (1 : ℝ)) ⟨r.1 + 1, by omega⟩ by
            simp [cylCrossProj_def, hn0]]
          simp [EuclideanSpace.single, hiff]
        rw [hcp]
  by_cases hj : j.1 = 0
  · refine ⟨1, zero_le_one, fun {a b} ↦ ⟨HolderSpace.const (if i.1 = 0 then (1 : ℝ) else 0),
      fun p ↦ by simp [hfd_eq, hj], ?_⟩⟩
    exact (HolderSpace.norm_const_le _).trans (by split_ifs <;> simp)
  · by_cases hi : i.1 = 0
    · refine ⟨0, le_rfl, fun {a b} ↦ ⟨0, fun p ↦ by simp [hfd_eq, hj, hi], by simp⟩⟩
    · let g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun z ↦
        fderiv ℝ (toFunExt A m) z (EuclideanSpace.single ⟨i.1 - 1, by omega⟩ 1) ⟨j.1 - 1, by omega⟩
      have hg_cd : ContDiff ℝ 1 g := by
        have h1 : ContDiff ℝ 1 (fderiv ℝ (toFunExt A m)) :=
          hcd_to.fderiv_right (by simp : (1 + 1 : WithTop ℕ∞) ≤ ∞)
        have h2 : ContDiff ℝ 1 (fun z ↦
            fderiv ℝ (toFunExt A m) z
              (EuclideanSpace.single (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) (1 : ℝ))) :=
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n - 1)))
            (EuclideanSpace.single (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) (1 : ℝ))).contDiff.comp h1
        exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1 - 1, by omega⟩ : Fin (n - 1))).contDiff.comp h2
      have hg_supp : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_toFunExt A m)
          fun z hz ↦ ?_
        by_contra hnot
        have hev : toFunExt A m =ᶠ[𝓝 z] fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport (toFunExt A m)).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have h0 : g z = 0 := by
          dsimp only [g]; rw [hev.fderiv_eq, fderiv_const_apply]; simp
        exact hz h0
      obtain ⟨C, hC_nn, hC⟩ := exists_crossSupport_holder hn0 hα hg_cd hg_supp
      refine ⟨C, hC_nn, fun {a b} ↦ ?_⟩
      obtain ⟨J, hJ_eq, hJ_norm⟩ := hC (a := a) (b := b)
      exact ⟨J, fun p ↦ by rw [hJ_eq p, hfd_eq]; simp [hj, hi, g], hJ_norm⟩

private lemma exists_partialDeriv_boundaryRaw_bound (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) (i : Fin n),
      let W := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
          (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
          (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m)))
        (compSmoothSpatialParabolicC2 (by norm_num) (hLip_to hn A m) u)
      ‖partialDerivHolderL (by norm_num) i W‖ ≤
        C_W * (‖valueHolderL (by norm_num) u‖ + ‖spatialFDerivHolderL (by norm_num) u‖) := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let q_ck := ckHolder2OfCrossSupport hn0 hα
    (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
    (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))
  let L_to : ℝ≥0 := (exists_isBoundedC2Lip_cylToFunExt hn0 A m).choose
  have hJ : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ},
      ∃ J : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p, J p = fderiv ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space
          (EuclideanSpace.single i 1) j) ∧ ‖J‖ ≤ C :=
    fun i j ↦ exists_cylToFunExt_jacobian_holder hn A m i j
  let C_J : Fin n → Fin n → ℝ := fun i j ↦ (hJ i j).choose
  have hCJ_nn : ∀ i j, 0 ≤ C_J i j := fun i j ↦ (hJ i j).choose_spec.1
  let K_to : ℝ := max (L_to : ℝ) 1
  have hKto_nn : 0 ≤ K_to := le_trans zero_le_one (le_max_right _ _)
  let C_W : ℝ := 24 * ‖q_ck‖ * K_to +
    24 * ‖q_ck‖ * (∑ i : Fin n, ∑ j : Fin n, C_J i j) * K_to
  have hCW_nn : 0 ≤ C_W := by
    have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, C_J i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCJ_nn i j
    positivity
  refine ⟨C_W, hCW_nn, fun {a b} {hab} u i ↦ ?_⟩
  dsimp only
  let q_par := parabolicC2OfCrossSupport hn0 hα hab
    (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
    (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))
  let U := compSmoothSpatialParabolicC2 hα (hLip_to hn A m) u
  let W := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα q_par U
  have hLip : LipschitzWith L_to (cylToFunExt A m) :=
    (isBoundedC2Lip_iff.mp (hLip_to hn A m)).2.1
  have hJ_slab : ∀ j : Fin n,
      ∃ J : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p, J p = fderiv ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space
          (EuclideanSpace.single i 1) j) ∧ ‖J‖ ≤ C_J i j :=
    fun j ↦ (hJ i j).choose_spec.2
  let J : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    fun j ↦ (hJ_slab j).choose
  have hJ_eq : ∀ j p, J j p = fderiv ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space
      (EuclideanSpace.single i 1) j := fun j p ↦ (hJ_slab j).choose_spec.1 p
  have hJ_norm : ∀ j, ‖J j‖ ≤ C_J i j := fun j ↦ (hJ_slab j).choose_spec.2
  have hdecomp : partialDerivHolderL hα i W =
      mulHolderL (partialDerivHolderL hα i q_par)
        (compSpatialHolderL hLip (valueHolderL hα u)) +
      mulHolderL (valueHolderL hα q_par)
        (∑ j : Fin n, mulHolderL (J j) (compSpatialHolderL hLip (partialDerivHolderL hα j u))) := by
    ext p
    rw [partialDerivHolderL_apply, HolderSpace.add_apply, mulHolderL_apply, mulHolderL_apply,
      HolderSpace.sum_apply, partialDerivHolderL_apply, valueHolderL_apply,
      compSpatialHolderL_apply, valueHolderL_apply]
    simp only [W, ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hfd_U : spatialFDerivL U p (EuclideanSpace.single i 1) =
        ∑ j : Fin n, J j p * (compSpatialHolderL hLip (partialDerivHolderL hα j u)) p := by
      rw [← slabMk_space_slabTime p, ← U.fderiv_eq (slabTime p)]
      have hslice : (fun w ↦ U (slabMk w (slabTime p))) =
          (fun x ↦ u (slabMk x (slabTime p))) ∘ cylToFunExt A m := by
        ext w; simp [U, compSmoothSpatialParabolicC2_apply, slabSpatialMap_slabMk]
      rw [hslice]
      have hΦ_d : DifferentiableAt ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space :=
        ((isBoundedC2Lip_iff.mp (hLip_to hn A m)).1.differentiable (by norm_num)) _
      have hu_d : DifferentiableAt ℝ (fun x ↦ u (slabMk x (slabTime p)))
          (cylToFunExt A m (p : ParabolicSpaceTime _).space) :=
        (u.hasSpatialFDerivAt (slabTime p) _).differentiableAt
      rw [fderiv_comp _ hu_d hΦ_d, ContinuousLinearMap.comp_apply, u.fderiv_eq]
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      let v := fderiv ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space
        (EuclideanSpace.single i 1)
      have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
        simpa [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          (e.sum_repr v).symm
      conv_lhs => rw [show fderiv ℝ (cylToFunExt A m) (p : ParabolicSpaceTime _).space
        (EuclideanSpace.single i 1) = v from rfl, hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, slabMk_space_slabTime p, hJ_eq j p, compSpatialHolderL_apply,
        partialDerivHolderL_apply, ← slabSpatialMap_slabMk, slabMk_space_slabTime]
    rw [hfd_U, show (valueL U) p = (valueL u) (slabSpatialMap (cylToFunExt A m) p) from
      compSmoothSpatialParabolicC2_apply hα (hLip_to hn A m) u p]
    simp only [mulHolderL_apply]
    ring
  rw [hdecomp]
  have hq_norm : ‖q_par‖ ≤ ‖q_ck‖ := by
    dsimp only [q_par, q_ck]; exact norm_parabolicC2OfCrossSupport_le hn0 hα hab _ _
  have hq_24 := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα q_par
  have hq_val : ‖valueHolderL hα q_par‖ ≤ 24 * ‖q_ck‖ := by
    linarith [hq_24, hq_norm, norm_nonneg (spatialFDerivHolderL hα q_par)]
  have hq_dx : ‖partialDerivHolderL hα i q_par‖ ≤ 24 * ‖q_ck‖ := by
    have h1 := norm_partialDerivHolderL_apply_le hα i q_par
    linarith [h1, hq_24, hq_norm, norm_nonneg (valueHolderL hα q_par)]
  have hcomp_op : ‖compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip‖ ≤
      K_to := by
    have h1 := norm_compSpatialHolderL_le (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip
    have h2 : ((max L_to 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ) ≤ K_to := by
      have hge1 : (1 : ℝ) ≤ ((max L_to 1 : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right L_to 1
      have hpow : ((max L_to 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
          ((max L_to 1 : ℝ≥0) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
      simpa [K_to] using hpow
    exact h1.trans (max_le (le_max_right _ _) h2)
  have hT1 : ‖mulHolderL (partialDerivHolderL hα i q_par)
      (compSpatialHolderL hLip (valueHolderL hα u))‖ ≤
      24 * ‖q_ck‖ * K_to * ‖valueHolderL hα u‖ := by
    have h1 := norm_mulHolderL_apply_le (partialDerivHolderL hα i q_par)
      (compSpatialHolderL hLip (valueHolderL hα u))
    have h2 : ‖compSpatialHolderL hLip (valueHolderL hα u)‖ ≤ K_to * ‖valueHolderL hα u‖ := by
      have ha := (compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip).le_opNorm
        (valueHolderL hα u)
      have hb := mul_le_mul_of_nonneg_right hcomp_op (norm_nonneg (valueHolderL hα u))
      linarith
    calc _ ≤ ‖partialDerivHolderL hα i q_par‖ * ‖compSpatialHolderL hLip (valueHolderL hα u)‖ := h1
      _ ≤ (24 * ‖q_ck‖) * (K_to * ‖valueHolderL hα u‖) :=
        mul_le_mul hq_dx h2 (norm_nonneg _) (by positivity)
      _ = 24 * ‖q_ck‖ * K_to * ‖valueHolderL hα u‖ := by ring
  have hsum_j : ‖∑ j : Fin n,
      mulHolderL (J j) (compSpatialHolderL hLip (partialDerivHolderL hα j u))‖ ≤
      (∑ j : Fin n, C_J i j) * K_to * ‖spatialFDerivHolderL hα u‖ := by
    calc _ ≤ ∑ j : Fin n, ‖mulHolderL (J j)
            (compSpatialHolderL hLip (partialDerivHolderL hα j u))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, C_J i j * (K_to * ‖spatialFDerivHolderL hα u‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := norm_mulHolderL_apply_le (J j)
          (compSpatialHolderL hLip (partialDerivHolderL hα j u))
        have h2 : ‖compSpatialHolderL hLip (partialDerivHolderL hα j u)‖ ≤
            K_to * ‖spatialFDerivHolderL hα u‖ := by
          have ha := (compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b)
            (F := ℝ) hLip).le_opNorm (partialDerivHolderL hα j u)
          have hb := norm_partialDerivHolderL_apply_le hα j u
          have hc : ‖compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip‖ *
              ‖partialDerivHolderL hα j u‖ ≤ K_to * ‖spatialFDerivHolderL hα u‖ :=
            mul_le_mul hcomp_op hb (norm_nonneg _) hKto_nn
          linarith
        exact h1.trans (mul_le_mul (hJ_norm j) h2 (norm_nonneg _) (hCJ_nn i j))
      _ = (∑ j : Fin n, C_J i j) * K_to * ‖spatialFDerivHolderL hα u‖ := by
        rw [← Finset.sum_mul, mul_assoc]
  have hT2 : ‖mulHolderL (valueHolderL hα q_par)
      (∑ j : Fin n, mulHolderL (J j) (compSpatialHolderL hLip (partialDerivHolderL hα j u)))‖ ≤
      24 * ‖q_ck‖ * (∑ i' : Fin n, ∑ j : Fin n, C_J i' j) * K_to *
        ‖spatialFDerivHolderL hα u‖ := by
    have h1 := norm_mulHolderL_apply_le (valueHolderL hα q_par)
      (∑ j : Fin n, mulHolderL (J j) (compSpatialHolderL hLip (partialDerivHolderL hα j u)))
    have hsing : ∑ j : Fin n, C_J i j ≤ ∑ i' : Fin n, ∑ j : Fin n, C_J i' j :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hCJ_nn i' j) (Finset.mem_univ i)
    calc _ ≤ (24 * ‖q_ck‖) * ((∑ j : Fin n, C_J i j) * K_to * ‖spatialFDerivHolderL hα u‖) :=
          h1.trans (mul_le_mul hq_val hsum_j (norm_nonneg _) (by positivity))
      _ ≤ (24 * ‖q_ck‖) *
            ((∑ i' : Fin n, ∑ j : Fin n, C_J i' j) * K_to * ‖spatialFDerivHolderL hα u‖) := by
          gcongr
      _ = 24 * ‖q_ck‖ * (∑ i' : Fin n, ∑ j : Fin n, C_J i' j) * K_to *
            ‖spatialFDerivHolderL hα u‖ := by ring
  have hadd := norm_add_le
    (mulHolderL (partialDerivHolderL hα i q_par) (compSpatialHolderL hLip (valueHolderL hα u)))
    (mulHolderL (valueHolderL hα q_par)
      (∑ j : Fin n, mulHolderL (J j) (compSpatialHolderL hLip (partialDerivHolderL hα j u))))
  have h1_le : 24 * ‖q_ck‖ * K_to * ‖valueHolderL hα u‖ ≤ C_W * ‖valueHolderL hα u‖ := by
    have hs : 0 ≤ 24 * ‖q_ck‖ * (∑ i' : Fin n, ∑ j : Fin n, C_J i' j) * K_to := by
      have : 0 ≤ ∑ i' : Fin n, ∑ j : Fin n, C_J i' j :=
        Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hCJ_nn i' j
      positivity
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_W]; linarith) (norm_nonneg _)
  have h2_le : 24 * ‖q_ck‖ * (∑ i' : Fin n, ∑ j : Fin n, C_J i' j) * K_to *
      ‖spatialFDerivHolderL hα u‖ ≤ C_W * ‖spatialFDerivHolderL hα u‖ := by
    have hq_nn : 0 ≤ 24 * ‖q_ck‖ * K_to := by positivity
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_W]; linarith) (norm_nonneg _)
  linarith only [hadd, hT1, hT2, h1_le, h2_le]

private lemma op_zero_of_eq_zero_nhds {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {U : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b)} (hU : IsOpen U)
    (h0 : ∀ q ∈ U, u q = 0) {p : slab (E := EuclideanSpace ℝ (Fin n)) a b} (hp : p ∈ U) :
    u p = 0 ∧ spatialFDerivL u p = 0 ∧ spatialSecondFDerivL u p = 0 ∧ timeDerivL u p = 0 := by
  have heq : EqOn u (0 : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) U :=
    fun q hq ↦ by simpa using h0 q hq
  have hfx := eqOn_spatialFDerivL_of_eqOn hU heq hp
  have hfxx := eqOn_spatialSecondFDerivL_of_eqOn hU heq hp
  have hft : timeDerivL u p = 0 := by
    have ht_open : IsOpen {s : ℝ | slabMk (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
        (projIcc a b hab.le s) ∈ U} := by
      have hcont : Continuous (fun s : ℝ ↦
          slabMk (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
            (projIcc a b hab.le s)) :=
        (continuous_slabMk (E := EuclideanSpace ℝ (Fin n)) (a := a) (b := b)).comp
          (continuous_const.prodMk (continuous_projIcc (h := hab.le)))
      exact hU.preimage hcont
    have hp_s : (slabTime p : ℝ) ∈
        {s : ℝ | slabMk (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
          (projIcc a b hab.le s) ∈ U} := by
      change slabMk (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
        (projIcc a b hab.le (slabTime p : ℝ)) ∈ U
      rw [projIcc_of_mem hab.le (slabTime p).2, slabMk_space_slabTime]
      exact hp
    have hev : timeExtension hab.le u (p : ParabolicSpaceTime _).space =ᶠ[𝓝 (slabTime p : ℝ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ht_open.mem_nhds hp_s] with s hs
      rw [timeExtension_def]
      exact h0 _ hs
    have hd0 : HasDerivWithinAt (timeExtension hab.le u (p : ParabolicSpaceTime _).space)
        0 (Icc a b) (slabTime p) :=
      (hasDerivAt_const (slabTime p : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds) (by
          rw [timeExtension_def]; dsimp only
          rw [projIcc_of_mem hab.le (slabTime p).2, slabMk_space_slabTime]
          exact h0 p hp)
    have hd1 := u.hasTimeDerivWithinAt (p : ParabolicSpaceTime _).space (slabTime p)
    have huq := uniqueDiffOn_Icc hab (slabTime p) (slabTime p).2
    have hEq := (hd1.derivWithin huq).symm.trans (hd0.derivWithin huq)
    simpa [slabMk_space_slabTime] using hEq
  exact ⟨h0 p hp, by simpa using hfx, by simpa using hfxx, hft⟩

private lemma timeDerivL_lsmul_constTime {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hχ : timeDerivL χ = 0) (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)) χ u) p = χ p * timeDerivL u p := by
  rw [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂, hχ, HolderSpace.zero_apply]
  simp

private lemma norm_heatProdRHS_le (hn0 : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk_cd : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {K_k C_ψ : ℝ} (hKk_nn : 0 ≤ K_k) (hCψ_nn : 0 ≤ C_ψ) {a b : ℝ} {hab : a < b}
    (hK_k : ∀ i : Fin n,
      ‖cylDriftField hn0 A hk_cd hR (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b i‖ ≤ K_k)
    (ψ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hψ_norm : ‖ψ‖ ≤ C_ψ)
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ) :
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    ‖mulHolderL (valueHolderL hα ψ)
        (g + ∑ i : Fin n,
          mulHolderL (cylDriftField hn0 A hk_cd hR hα a b i) (partialDerivHolderL hα i u)) +
      heatCommutatorL hα ψ u‖ ≤
      (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) *
        (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let drift := ∑ i : Fin n, mulHolderL (cylDriftField hn0 A hk_cd hR hα a b i)
    (partialDerivHolderL hα i u)
  have hψ_val : ‖valueHolderL hα ψ‖ ≤ 24 * C_ψ := by
    have h1 := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα ψ
    linarith only [h1, hψ_norm, norm_nonneg (spatialFDerivHolderL hα ψ)]
  have hsum_drift : ‖drift‖ ≤ (n : ℝ) * K_k * ‖spatialFDerivHolderL hα u‖ := by
    calc ‖drift‖ ≤ ∑ i : Fin n, ‖mulHolderL (cylDriftField hn0 A hk_cd hR hα a b i)
            (partialDerivHolderL hα i u)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, K_k * ‖spatialFDerivHolderL hα u‖ := Finset.sum_le_sum fun i _ ↦
        (norm_mulHolderL_apply_le _ _).trans
          (mul_le_mul (hK_k i) (norm_partialDerivHolderL_apply_le hα i u) (norm_nonneg _) hKk_nn)
      _ = (n : ℝ) * K_k * ‖spatialFDerivHolderL hα u‖ := by simp [mul_assoc]
  have hT1 : ‖mulHolderL (valueHolderL hα ψ) (g + drift)‖ ≤
      (24 * C_ψ) * (‖g‖ + (n : ℝ) * K_k * ‖spatialFDerivHolderL hα u‖) := by
    have h1 := norm_mulHolderL_apply_le (valueHolderL hα ψ) (g + drift)
    have h2 := norm_add_le g drift
    exact h1.trans (mul_le_mul hψ_val (by linarith) (norm_nonneg _) (by positivity))
  have hT2 : ‖heatCommutatorL hα ψ u‖ ≤
      48 * (n : ℝ) * C_ψ * (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
    have h1 := norm_heatCommutatorL_apply_le hα ψ u
    have h2 : 48 * (n : ℝ) * ‖ψ‖ ≤ 48 * (n : ℝ) * C_ψ := by gcongr
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hadd := norm_add_le (mulHolderL (valueHolderL hα ψ) (g + drift)) (heatCommutatorL hα ψ u)
  have ha1 : 0 ≤ (24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) * ‖g‖ := by positivity
  have ha2 : 0 ≤ (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k) * ‖valueHolderL hα u‖ := by positivity
  have ha3 : 0 ≤ (24 * C_ψ) * ‖spatialFDerivHolderL hα u‖ := by positivity
  have hring : (24 * C_ψ) * (‖g‖ + (n : ℝ) * K_k * ‖spatialFDerivHolderL hα u‖) +
      48 * (n : ℝ) * C_ψ * (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) +
      (24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) * ‖g‖ +
      (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k) * ‖valueHolderL hα u‖ +
      (24 * C_ψ) * ‖spatialFDerivHolderL hα u‖ =
      (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) *
        (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by ring
  dsimp only [drift] at hadd; linarith only [hadd, hT1, hT2, ha1, ha2, ha3, hring]

private lemma boundaryRaw_op_eq_on_nonneg (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk_cd : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R) (Λ : ℝ) (m : Fin A.numCharts)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (hpde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL (by omega) A hk_cd hR (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) Λ hab u p = g p)
    (a_m : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (ha_m_eq : ∀ i j p, a_m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space)
    (η_h : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (hη_eq : ∀ p, η_h p = fermiBoxBump (d := n - 1) (3 * (A.chart m).r₀ / 4)
      (13 * (A.chart m).r₀ / 16) (3 * (A.chart m).ρ₀ / 4) (13 * (A.chart m).ρ₀ / 16)
      (by linarith [(A.chart m).r₀_pos]) (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) (by linarith [(A.chart m).ρ₀_pos])
      (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space))
    {L_to : ℝ≥0} (hLip : LipschitzWith L_to (cylToFunExt A m))
    (d_m : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (hd_eq : ∀ i p, d_m i p = cylChartDrift A m i
      (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space))
    (q : slab (E := EuclideanSpace ℝ (Fin n)) a b)
    (hq_nn : 0 ≤ (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩) :
    let hn0 : 0 < n := by omega
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    let ψ_par := parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_psi m) (A.hasCompactSupport_psi m)
    let q_par := parabolicC2OfCrossSupport hn0 hα hab
      (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
      (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))
    let W_m := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα
      q_par (compSmoothSpatialParabolicC2 hα (hLip_to hn A m) u)
    let F_m := mulHolderL (valueHolderL hα ψ_par)
        (g + ∑ i : Fin n,
          mulHolderL (cylDriftField hn0 A hk_cd hR hα a b i) (partialDerivHolderL hα i u)) +
      heatCommutatorL hα ψ_par u
    euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) W_m q =
      (mulHolderL η_h (compSpatialHolderL hLip F_m) +
        ∑ i : Fin n, mulHolderL (compSpatialHolderL hLip (d_m i)) (partialDerivHolderL hα i W_m))
        q := by
  intro hn0 hα ψ_par q_par W_m F_m
  let C := A.chart m
  let H_m : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    mulHolderL η_h (compSpatialHolderL hLip F_m) +
    ∑ i : Fin n, mulHolderL (compSpatialHolderL hLip (d_m i)) (partialDerivHolderL hα i W_m)
  change euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) W_m q = H_m q
  let w : EuclideanSpace ℝ (Fin n) := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
  let t := slabTime q
  by_cases hw_box : cylCrossProj w ∈ closedFermiBox (3 * C.r₀ / 4) (3 * C.ρ₀ / 4)
  · have hw13 : cylCrossProj w ∈ closedFermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16) :=
      mem_closedFermiBox_iff.mpr
        ⟨(mem_closedFermiBox_iff.mp hw_box).1.trans (by linarith [C.r₀_pos]),
         (mem_closedFermiBox_iff.mp hw_box).2.trans (by linarith [C.ρ₀_pos])⟩
    have hwf : cylCrossProj w ∈ fermiBox C.r₀ C.ρ₀ :=
      closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos]) hw_box
    let x := cylToFunExt A m w
    have hx_cl : x ∈ closure (cylDomain Ω) := by
      rw [closure_cylDomain hn0, mem_preimage, cylCrossProj_cylToFunExt (hn := hn0),
        toFunExt_eq_on A m hw13, C.mem_closure_iff (cylCrossProj w) hwf]
      rwa [← coord_one_eq_axialCoord_cylCrossProj hn]
    have hx_box : cylCrossProj x ∈ C.toFun '' closedFermiBox (3 * C.r₀ / 4) (3 * C.ρ₀ / 4) :=
      ⟨cylCrossProj w, hw_box,
        by rw [cylCrossProj_cylToFunExt (hn := hn0), toFunExt_eq_on A m hw13]⟩
    have hinv_x : cylInvFunExt A m x = w := cylInvFunExt_cylToFunExt_eq (hn := hn0) A m hw13
    have hη1 : η_h q = 1 := by rw [hη_eq q]; exact fermiBoxBump_eq_one _ _ _ _ hw_box
    let ψu := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα
      ψ_par u
    have hopen_img : IsOpen (C.toFun '' fermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16)) := by
      have heq : C.toFun '' fermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16) =
          (C.toFun '' fermiBox C.r₀ C.ρ₀) ∩
            C.invFun ⁻¹' fermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          have hzf : z ∈ fermiBox C.r₀ C.ρ₀ := mem_fermiBox_iff.mpr
            ⟨(mem_fermiBox_iff.mp hz).1.trans (by linarith [C.r₀_pos]),
             (mem_fermiBox_iff.mp hz).2.trans (by linarith [C.ρ₀_pos])⟩
          exact ⟨⟨z, hzf, rfl⟩, by simpa [C.left_inv z hzf] using hz⟩
        · rintro ⟨hy_tgt, hy_inv⟩; exact ⟨C.invFun y, hy_inv, C.right_inv y hy_tgt⟩
      rw [heq]
      exact C.contDiffOn_invFun.continuousOn.isOpen_inter_preimage C.open_target
        (isOpen_fermiBox _ _)
    have hx_in : x ∈ (cylCrossProj (n := n)) ⁻¹'
        (C.toFun '' fermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16)) :=
      ⟨cylCrossProj w, closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos])
        (by linarith [C.ρ₀_pos]) hw_box,
        by rw [cylCrossProj_cylToFunExt (hn := hn0), toFunExt_eq_on A m hw13]⟩
    have hev_slice : ((fun w' ↦ W_m (slabMk w' t)) ∘ cylInvFunExt A m) =ᶠ[𝓝 x]
        (fun y ↦ ψu (slabMk y t)) := by
      filter_upwards [(hopen_img.preimage continuous_cylCrossProj).mem_nhds hx_in] with y hy
      rcases hy with ⟨z, hz_open, hzy⟩
      have hz13 : z ∈ closedFermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16) :=
        mem_closedFermiBox_iff.mpr
          ⟨(mem_fermiBox_iff.mp hz_open).1.le, (mem_fermiBox_iff.mp hz_open).2.le⟩
      have hzf : z ∈ fermiBox C.r₀ C.ρ₀ := mem_fermiBox_iff.mpr
        ⟨(mem_fermiBox_iff.mp hz_open).1.trans (by linarith [C.r₀_pos]),
         (mem_fermiBox_iff.mp hz_open).2.trans (by linarith [C.ρ₀_pos])⟩
      have hinv_y : invFunExt A m (cylCrossProj y) = z := by
        rw [← hzy, invFunExt_eq_on A m ⟨z, hz13, rfl⟩, C.left_inv z hzf]
      have hto_inv : cylToFunExt A m (cylInvFunExt A m y) = y :=
        cylToFunExt_cylInvFunExt_eq (hn := hn0) A m ⟨z, hz13, hzy⟩
      have hpc_y : pullCutoff A m (A.psi m) (cylCrossProj (cylInvFunExt A m y)) =
          A.psi m (cylCrossProj y) := by
        rw [cylCrossProj_cylInvFunExt (hn := hn0), hinv_y, pullCutoff_of_mem A m hzf, hzy]
      simp only [Function.comp_apply, W_m, ψu,
        ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, q_par, ψ_par, parabolicC2OfCrossSupport_apply, space_slabMk,
        compSmoothSpatialParabolicC2_apply, slabSpatialMap_slabMk, hpc_y, hto_inv]
    have hlap_eq : Δ ((fun w' ↦ W_m (slabMk w' t)) ∘ cylInvFunExt A m) x =
        Δ (fun y ↦ ψu (slabMk y t)) x := by
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [(hev_slice.iteratedFDeriv ℝ 2).eq_of_nhds]
    have hlap_cr := laplacian_comp_cylInvFunExt hn A m hx_cl hx_box
      ((W_m.contDiff_spatialSlice t).contDiffAt)
    rw [hlap_eq, hinv_x] at hlap_cr
    have hlap_ψu : ∑ i : Fin n, spatialSecondFDerivL ψu (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        Δ (fun y ↦ ψu (slabMk y t)) x := by
      have h1 := euclideanParabolicOperatorL_one_apply hα ψu (slabMk x t)
      rw [euclideanParabolicOperatorL_apply] at h1
      simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, space_slabMk, slabTime_slabMk] at h1
      linarith
    have h2d_W : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ (fun w' ↦ W_m (slabMk w' t))) w
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        spatialSecondFDerivL W_m q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i j
      have h1 : fderiv ℝ (fun y ↦ W_m (slabMk y t)) =
          fun w' ↦ spatialFDerivL W_m (slabMk w' t) := funext fun w' ↦ W_m.fderiv_eq t w'
      rw [h1, W_m.fderiv_spatialFDeriv_eq t w, slabMk_space_slabTime]
    have h1d_W : ∀ i : Fin n, fderiv ℝ (fun w' ↦ W_m (slabMk w' t)) w
        (EuclideanSpace.single i 1) = partialDerivHolderL hα i W_m q := fun i ↦ by
      rw [W_m.fderiv_eq t w, partialDerivHolderL_apply, slabMk_space_slabTime]
    have hdt_W : timeDerivL W_m q = timeDerivL ψu (slabMk x t) := by
      have h1 : timeDerivL W_m q = pullCutoff A m (A.psi m) (cylCrossProj w) *
          timeDerivL u (slabMk x t) := by
        rw [timeDerivL_lsmul_constTime q_par _
          (timeDerivL_parabolicC2OfCrossSupport hn0 hα hab _ _) q,
          parabolicC2OfCrossSupport_apply, timeDerivL_compSmoothSpatialParabolicC2,
          ← slabMk_space_slabTime q, slabSpatialMap_slabMk, space_slabMk]
      have h2 : timeDerivL ψu (slabMk x t) = A.psi m (cylCrossProj x) *
          timeDerivL u (slabMk x t) := by
        rw [timeDerivL_lsmul_constTime ψ_par u
          (timeDerivL_parabolicC2OfCrossSupport hn0 hα hab _ _) (slabMk x t),
          parabolicC2OfCrossSupport_apply, space_slabMk]
      rw [h1, h2, cylCrossProj_cylToFunExt (hn := hn0), toFunExt_eq_on A m hw13,
        pullCutoff_of_mem A m hwf]
    have hval_W : W_m q = ψu (slabMk x t) := by
      conv_lhs => rw [← slabMk_space_slabTime q]
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [q_par, ψ_par]
      rw [parabolicC2OfCrossSupport_apply, parabolicC2OfCrossSupport_apply,
        compSmoothSpatialParabolicC2_apply, slabSpatialMap_slabMk, space_slabMk, space_slabMk,
        cylCrossProj_cylToFunExt (hn := hn0), toFunExt_eq_on A m hw13, pullCutoff_of_mem A m hwf]
    have hleib_ψu := heat_mul_eq_mul_heat_add_heatCommutatorL hα ψ_par u
      (timeDerivL_parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_psi m)
        (A.hasCompactSupport_psi m)) Λ (slabMk x t)
    have hF_x : F_m (slabMk x t) =
        euclideanParabolicOperatorL hα
          (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
          (HolderSpace.const (-Λ)) ψu (slabMk x t) := by
      rw [hleib_ψu]; dsimp only [F_m]
      rw [HolderSpace.add_apply, mulHolderL_apply, valueHolderL_apply]
      congr 1
      have hg_x := hpde (slabMk x t) (by simpa [space_slabMk] using hx_cl)
      rw [cylParabolicOpL_eq_euclidean, euclideanParabolicOperatorL_apply] at hg_x
      rw [euclideanParabolicOperatorL_apply]
      simp only [HolderSpace.add_apply, HolderSpace.sum_apply, mulHolderL_apply,
        partialDerivHolderL_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      congr 1; linarith
    have hheat_ψu : euclideanParabolicOperatorL hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
        (HolderSpace.const (-Λ)) ψu (slabMk x t) =
        timeDerivL ψu (slabMk x t) - Δ (fun y ↦ ψu (slabMk y t)) x + Λ * ψu (slabMk x t) := by
      rw [euclideanParabolicOperatorL_apply]
      simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      linarith
    have hH_val : H_m q = F_m (slabMk x t) +
        ∑ i : Fin n, cylChartDrift A m i (cylCrossProj x) * partialDerivHolderL hα i W_m q := by
      dsimp only [H_m]
      rw [HolderSpace.add_apply, mulHolderL_apply, hη1, one_mul, compSpatialHolderL_apply,
        HolderSpace.sum_apply]
      have hsq : slabSpatialMap (cylToFunExt A m) q = slabMk x t := by
        conv_lhs => rw [← slabMk_space_slabTime q, slabSpatialMap_slabMk]
      rw [hsq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mulHolderL_apply, compSpatialHolderL_apply, hsq, hd_eq i, space_slabMk]
    rw [hH_val, hF_x, hheat_ψu, euclideanParabolicOperatorL_apply]
    simp only [ha_m_eq, Pi.zero_apply, HolderSpace.zero_apply, HolderSpace.const_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    simp_rw [h2d_W, h1d_W] at hlap_cr
    rw [hdt_W, hval_W]; linarith
  · let U_out : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
      {p | cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∉
        closedFermiBox (3 * C.r₀ / 4) (3 * C.ρ₀ / 4)}
    have hUout_open : IsOpen U_out :=
      (isClosed_closedFermiBox _ _).isOpen_compl.preimage
        (continuous_cylCrossProj.comp (continuous_space.comp continuous_subtype_val))
    have hW_out : ∀ p ∈ U_out, W_m p = 0 := fun p hp ↦ by
      have hq0 : pullCutoff A m (A.psi m)
          (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) = 0 :=
        pullCutoff_eq_zero_of_not_mem A m (A.tsupport_psi_subset m) hp
      simp [W_m, q_par, hq0]
    obtain ⟨hW0, hWfx, hWfxx, hWft⟩ := op_zero_of_eq_zero_nhds W_m hUout_open hW_out hw_box
    have hPm0 : euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) W_m q = 0 := by
      rw [euclideanParabolicOperatorL_apply, hWft, hW0, hWfx, hWfxx]; simp
    have hsum0 : (∑ i : Fin n, mulHolderL (compSpatialHolderL hLip (d_m i))
        (partialDerivHolderL hα i W_m)) q = 0 := by
      rw [HolderSpace.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [mulHolderL_apply, partialDerivHolderL_apply, hWfx]; simp
    have hfirst0 : mulHolderL η_h (compSpatialHolderL hLip F_m) q = 0 := by
      rw [mulHolderL_apply]
      by_cases hw13 : cylCrossProj w ∈ closedFermiBox (13 * C.r₀ / 16) (13 * C.ρ₀ / 16)
      · have hwf : cylCrossProj w ∈ fermiBox C.r₀ C.ρ₀ :=
          closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos]) hw13
        let x := cylToFunExt A m w
        have hx_not_supp : cylCrossProj x ∉ tsupport (A.psi m) := by
          intro hmem
          obtain ⟨z, hz_box, hz_eq⟩ := A.tsupport_psi_subset m hmem
          have hzf : z ∈ fermiBox C.r₀ C.ρ₀ :=
            closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos]) hz_box
          have hcx : cylCrossProj x = C.toFun (cylCrossProj w) := by
            rw [cylCrossProj_cylToFunExt (hn := hn0), toFunExt_eq_on A m hw13]
          have hzw : z = cylCrossProj w := by
            have := congrArg C.invFun (hz_eq.trans hcx)
            rwa [C.left_inv z hzf, C.left_inv (cylCrossProj w) hwf] at this
          exact hw_box (hzw ▸ hz_box)
        let V_out : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
          {p | cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∉
            tsupport (A.psi m)}
        have hVout_open : IsOpen V_out :=
          (isClosed_tsupport (A.psi m)).isOpen_compl.preimage
            (continuous_cylCrossProj.comp (continuous_space.comp continuous_subtype_val))
        have hψ_out : ∀ p ∈ V_out, ψ_par p = 0 := fun p hp ↦ by
          rw [parabolicC2OfCrossSupport_apply]; exact image_eq_zero_of_notMem_tsupport hp
        let qx := slabSpatialMap (cylToFunExt A m) q
        have hqx_in : qx ∈ V_out := by simpa [V_out, qx, space_slabSpatialMap, x] using hx_not_supp
        obtain ⟨hψ0, hψfx, hψfxx, -⟩ := op_zero_of_eq_zero_nhds ψ_par hVout_open hψ_out hqx_in
        have hF0 : F_m qx = 0 := by
          dsimp only [F_m]
          rw [HolderSpace.add_apply, mulHolderL_apply, valueHolderL_apply, hψ0, zero_mul,
            zero_add, heatCommutatorL_apply, hψfx, hψfxx]; simp
        rw [compSpatialHolderL_apply, hF0, mul_zero]
      · have hη0 : η_h q = 0 := by
          rw [hη_eq q]
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦
            hw13 (tsupport_fermiBoxBump_subset _ _ _ _ hmem)
        rw [hη0, zero_mul]
    rw [hPm0]; dsimp only [H_m]; rw [HolderSpace.add_apply, hfirst0, hsum0, add_zero]

private lemma exists_atlasBoundary_op_bound_one (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk_cd : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {K_A K_k K_d : ℝ} (hKk_nn : 0 ≤ K_k) (hKd_nn : 0 ≤ K_d)
    (hA_met : ∀ {a b : ℝ} (m : Fin A.numCharts),
      ∃ a_m : Fin n → Fin n →
          HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ i j p, a_m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space) ∧
        IsUniformlyParabolic a_m (1 / 2) 3 ∧ ∀ i j, ‖a_m i j‖ ≤ K_A)
    (hK_k : ∀ {t₀ t₁ : ℝ} (i : Fin n),
      ‖cylDriftField (by omega) A hk_cd hR (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) t₀ t₁ i‖ ≤ K_k)
    (hK_d : ∀ {t₀ t₁ : ℝ} (m : Fin A.numCharts) (i : Fin n),
      ∃ d : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ,
        (∀ p, d p = cylChartDrift A m i
          (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space)) ∧
        ‖d‖ ≤ K_d)
    (Λ : ℝ) (m : Fin A.numCharts) :
    ∃ B_m : ℝ, 0 ≤ B_m ∧ ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
      (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A hk_cd hR (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) Λ hab u p =
            g p) →
      ∃ a_m : Fin n → Fin n →
          HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        IsUniformlyParabolic a_m (1 / 2) 3 ∧ (∀ i j, ‖a_m i j‖ ≤ K_A) ∧
        ‖euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a_m 0
            (HolderSpace.const (-Λ)) (atlasBoundary hn A m u hu_neu)‖ ≤
          B_m * (‖g‖ + ‖valueHolderL (by norm_num) u‖ +
            ‖spatialFDerivHolderL (by norm_num) u‖) := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let C := A.chart m
  let C_ψ : ℝ :=
    ‖ckHolder2OfCrossSupport hn0 hα (A.contDiff_psi m) (A.hasCompactSupport_psi m)‖
  let η := fermiBoxBump (d := n - 1) (3 * C.r₀ / 4) (13 * C.r₀ / 16)
    (3 * C.ρ₀ / 4) (13 * C.ρ₀ / 16) (by linarith [C.r₀_pos]) (by linarith [C.r₀_pos])
    (by linarith [C.ρ₀_pos]) (by linarith [C.ρ₀_pos])
  obtain ⟨C_η, hCη_nn, hη_slab⟩ := exists_crossSupport_holder hn0 hα
    ((contDiff_fermiBoxBump hd _ _ _ _).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedFermiBox hd _ _)
      (fun z hz ↦ tsupport_fermiBoxBump_subset _ _ _ _ (subset_tsupport _ hz))) (φ := η)
  obtain ⟨C_W, hCW_nn, hCW_bd⟩ := exists_partialDeriv_boundaryRaw_bound hn A m
  let L_to : ℝ≥0 := (exists_isBoundedC2Lip_cylToFunExt hn0 A m).choose
  have hLip : LipschitzWith L_to (cylToFunExt A m) :=
    (isBoundedC2Lip_iff.mp (hLip_to hn A m)).2.1
  let K_to : ℝ := max (L_to : ℝ) 1
  have hKto_nn : 0 ≤ K_to := le_trans zero_le_one (le_max_right _ _)
  let B_m : ℝ :=
    C_η * K_to * (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) +
      (n : ℝ) * (K_to * K_d) * C_W
  have hBm_nn : 0 ≤ B_m := by positivity
  refine ⟨B_m, hBm_nn, fun {a b} {hab} u hu_neu g hpde ↦ ?_⟩
  obtain ⟨a_m, ha_m_eq, ha_m_up, ha_m_K⟩ := hA_met (a := a) (b := b) m
  refine ⟨a_m, ha_m_up, ha_m_K, ?_⟩
  obtain ⟨η_h, hη_eq, hη_norm⟩ := hη_slab (a := a) (b := b)
  let ψ_par := parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_psi m) (A.hasCompactSupport_psi m)
  let q_par := parabolicC2OfCrossSupport hn0 hα hab
    (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
    (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))
  let W_m := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα
    q_par (compSmoothSpatialParabolicC2 hα (hLip_to hn A m) u)
  let d_m : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    fun i ↦ (hK_d (t₀ := a) (t₁ := b) m i).choose
  have hd_eq : ∀ i p, d_m i p =
      cylChartDrift A m i
        (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) :=
    fun i p ↦ (hK_d (t₀ := a) (t₁ := b) m i).choose_spec.1 p
  have hd_norm : ∀ i, ‖d_m i‖ ≤ K_d := fun i ↦ (hK_d (t₀ := a) (t₁ := b) m i).choose_spec.2
  let F_m : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    mulHolderL (valueHolderL hα ψ_par)
      (g + ∑ i : Fin n,
        mulHolderL (cylDriftField hn0 A hk_cd hR hα a b i) (partialDerivHolderL hα i u)) +
    heatCommutatorL hα ψ_par u
  let H_m : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    mulHolderL η_h (compSpatialHolderL hLip F_m) +
    ∑ i : Fin n, mulHolderL (compSpatialHolderL hLip (d_m i)) (partialDerivHolderL hα i W_m)
  let U_pos : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
    {q | 0 < (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩}
  have hUpos_open : IsOpen U_pos :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin n)).continuous.comp
        (continuous_space.comp continuous_subtype_val))
  have hVW_pos : EqOn (atlasBoundary hn A m u hu_neu) W_m U_pos := fun q hq ↦ by
    have hnn : 0 ≤ (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ :=
      le_of_lt hq
    rw [atlasBoundary_of_nonneg hn A m u hu_neu hnn]
    simp [W_m, q_par, compSmoothSpatialParabolicC2_apply]
  have hPm_VW : ∀ q ∈ U_pos,
      euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
          (atlasBoundary hn A m u hu_neu) q =
        euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) W_m q := fun q hq ↦ by
    have hfx := eqOn_spatialFDerivL_of_eqOn hUpos_open hVW_pos hq
    have hfxx := eqOn_spatialSecondFDerivL_of_eqOn hUpos_open hVW_pos hq
    have hft : timeDerivL (atlasBoundary hn A m u hu_neu) q = timeDerivL W_m q := by
      let qs := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
      have h1 := (atlasBoundary hn A m u hu_neu).derivWithin_eq qs (slabTime q)
      have h2 := W_m.derivWithin_eq qs (slabTime q)
      have heq : timeExtension hab.le (atlasBoundary hn A m u hu_neu) qs =
          timeExtension hab.le W_m qs := by
        ext s; rw [timeExtension_def, timeExtension_def]
        exact hVW_pos (by simpa [U_pos, space_slabMk, qs] using hq)
      rw [slabMk_space_slabTime] at h1 h2; rw [← h1, ← h2, heq]
    rw [euclideanParabolicOperatorL_apply, euclideanParabolicOperatorL_apply,
      hft, hVW_pos hq, hfx, hfxx]
  have hPm_WH : ∀ q : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      0 ≤ (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ →
      euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) W_m q = H_m q :=
    fun q hq_nn ↦ boundaryRaw_op_eq_on_nonneg hn A hk_cd hR Λ m u g hpde a_m ha_m_eq η_h hη_eq
      hLip d_m hd_eq q hq_nn
  have hPm_nonneg : ∀ q : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      0 ≤ (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ →
      euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
          (atlasBoundary hn A m u hu_neu) q = H_m q := by
    intro q hq_nn
    let S : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
      {p | euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
          (atlasBoundary hn A m u hu_neu) p = H_m p}
    have hS_closed : IsClosed S := isClosed_eq
      (euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
        (atlasBoundary hn A m u hu_neu)).continuous H_m.continuous
    have hsub : U_pos ⊆ S := fun p hp ↦ (hPm_VW p hp).trans (hPm_WH p (le_of_lt hp))
    have hq_cl : q ∈ closure U_pos := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
      let qs : EuclideanSpace ℝ (Fin n) :=
        (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
      let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)
      let p' : slab (E := EuclideanSpace ℝ (Fin n)) a b := slabMk (qs + δ • e1) (slabTime q)
      refine ⟨p', ?_, ?_⟩
      · change 0 < (slabMk (qs + δ • e1) (slabTime q) :
            ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩
        rw [space_slabMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have he1 : e1 ⟨1, by omega⟩ = 1 := by simp [e1]
        rw [he1, mul_one]; linarith
      · change dist (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)))
          (p' : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) < ε
        rw [ParabolicSpaceTime.dist_eq, space_slabMk, time_slabMk, coe_slabTime, sub_self,
          abs_zero, Real.sqrt_zero, add_zero, dist_eq_norm]
        have hsub_eq : qs - (qs + δ • e1) = -(δ • e1) := by abel
        have hnorm : ‖qs - (qs + δ • e1)‖ = δ := by
          rw [hsub_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; simp [e1]
        change ‖qs - (qs + δ • e1)‖ < ε; rw [hnorm]; dsimp only [δ]; linarith
    exact closure_minimal hsub hS_closed hq_cl
  have hPm_eq : euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
      (atlasBoundary hn A m u hu_neu) = evenReflectHolderL hn H_m := by
    ext q
    rw [evenReflectHolderL_apply]
    by_cases hq_nn : 0 ≤ (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩
    · have habs : slabSpaceMap (absNormal hn) q = q := by
        conv_lhs => rw [← slabMk_space_slabTime q, slabSpaceMap_slabMk,
          absNormal_eq_self_of_nonneg hn hq_nn, slabMk_space_slabTime]
      rw [habs, hPm_nonneg q hq_nn]
    · have hq_np : (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ ≤ 0 :=
        le_of_not_ge hq_nn
      have href_nn : 0 ≤ (slabSpaceMap (reflectNormalCLM hn) q :
          ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ := by
        conv_rhs => rw [← slabMk_space_slabTime q, slabSpaceMap_slabMk, space_slabMk]
        rw [reflectNormalCLM_apply, reflectNormalLIE_apply]; simp; linarith
      have heq_ref : slabSpaceMap (reflectNormalCLM hn) q = slabSpaceMap (absNormal hn) q := by
        conv_lhs => rw [← slabMk_space_slabTime q, slabSpaceMap_slabMk]
        conv_rhs => rw [← slabMk_space_slabTime q, slabSpaceMap_slabMk]
        rw [reflectNormalCLM_apply, absNormal_eq_reflect_of_nonpos hn hq_np]
      have heven := euclideanParabolicOperatorL_cylMetric_compSpatialL_reflect hn hα A m a_m
        ha_m_eq Λ (atlasBoundary hn A m u hu_neu) q
      rw [compSpatialL_reflect_atlasBoundary hn A m u hu_neu] at heven
      rw [heven, hPm_nonneg _ href_nn, heq_ref]
  rw [hPm_eq]
  have href_norm : ‖evenReflectHolderL hn H_m‖ ≤ ‖H_m‖ :=
    ((evenReflectHolderL (α := (1 / 2 : ℝ≥0)) (Y := ℝ) (a := a) (b := b) hn).le_opNorm H_m).trans
      (mul_le_of_le_one_left (norm_nonneg H_m)
        (norm_evenReflectHolderL_le_one (α := (1 / 2 : ℝ≥0)) (Y := ℝ) (a := a) (b := b) hn))
  have hcomp_op : ‖compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip‖ ≤
      K_to := by
    have h1 := norm_compSpatialHolderL_le (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip
    have hge1 : (1 : ℝ) ≤ ((max L_to 1 : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right L_to 1
    have hpow : ((max L_to 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
        ((max L_to 1 : ℝ≥0) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    exact h1.trans (max_le (le_max_right _ _) (by simpa [K_to, L_to] using hpow))
  have hψ_norm : ‖ψ_par‖ ≤ C_ψ := by
    dsimp only [ψ_par, C_ψ]; exact norm_parabolicC2OfCrossSupport_le hn0 hα hab _ _
  have hFm_norm : ‖F_m‖ ≤
      (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) *
        (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) :=
    norm_heatProdRHS_le hn0 A hk_cd hR (C_ψ := C_ψ) hKk_nn (norm_nonneg _) (fun i ↦ hK_k i)
      ψ_par u hψ_norm g
  have hH1 : ‖mulHolderL η_h (compSpatialHolderL hLip F_m)‖ ≤
      C_η * K_to * (24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) *
        (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
    have h1 := norm_mulHolderL_apply_le η_h (compSpatialHolderL hLip F_m)
    have h2 : ‖compSpatialHolderL hLip F_m‖ ≤ K_to * ‖F_m‖ := by
      have ha := (compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b)
        (F := ℝ) hLip).le_opNorm F_m
      have hb := mul_le_mul_of_nonneg_right hcomp_op (norm_nonneg F_m)
      linarith
    have h3 : ‖η_h‖ * ‖compSpatialHolderL hLip F_m‖ ≤ C_η * (K_to * ‖F_m‖) :=
      mul_le_mul hη_norm h2 (norm_nonneg _) hCη_nn
    have h4 : C_η * K_to * ‖F_m‖ ≤
        C_η * K_to * ((24 * C_ψ + 24 * C_ψ * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ) *
          (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) :=
      mul_le_mul_of_nonneg_left hFm_norm (mul_nonneg hCη_nn hKto_nn)
    linarith
  have hH2 : ‖∑ i : Fin n,
      mulHolderL (compSpatialHolderL hLip (d_m i)) (partialDerivHolderL hα i W_m)‖ ≤
      (n : ℝ) * (K_to * K_d) * C_W *
        (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
    calc _ ≤ ∑ i : Fin n, ‖mulHolderL (compSpatialHolderL hLip (d_m i))
            (partialDerivHolderL hα i W_m)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (K_to * K_d) *
            (C_W * (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := norm_mulHolderL_apply_le (compSpatialHolderL hLip (d_m i))
          (partialDerivHolderL hα i W_m)
        have h2 : ‖compSpatialHolderL hLip (d_m i)‖ ≤ K_to * K_d := by
          have ha := (compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b)
            (F := ℝ) hLip).le_opNorm (d_m i)
          have hb : ‖compSpatialHolderL (α := (1 / 2 : ℝ≥0)) (a := a) (b := b) (F := ℝ) hLip‖ *
              ‖d_m i‖ ≤ K_to * K_d :=
            mul_le_mul hcomp_op (hd_norm i) (norm_nonneg _) hKto_nn
          linarith
        exact h1.trans (mul_le_mul h2 (hCW_bd u i) (norm_nonneg _) (mul_nonneg hKto_nn hKd_nn))
      _ = (n : ℝ) * (K_to * K_d) * C_W *
            (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by simp [mul_assoc]
      _ ≤ (n : ℝ) * (K_to * K_d) * C_W *
            (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
        have hcoeff : 0 ≤ (n : ℝ) * (K_to * K_d) * C_W := by positivity
        nlinarith [norm_nonneg g]
  have hHadd := norm_add_le (mulHolderL η_h (compSpatialHolderL hLip F_m))
    (∑ i : Fin n, mulHolderL (compSpatialHolderL hLip (d_m i)) (partialDerivHolderL hα i W_m))
  dsimp only [H_m] at href_norm ⊢; dsimp only [B_m]; linarith

/-- **Slab-independent RHS Hölder bounds for both interior and boundary atlas pieces**: if `u`
solves `cylParabolicOpL Λ u = g` on `closure (cylDomain Ω) × [a, b]`, then the global heat
operator on `atlasInterior u` and the global metric operator `P_m` on `atlasBoundary m u` are
bounded in `HolderSpace (1 / 2)` by `C_op * (‖g‖ + ‖valueHolderL u‖ + ‖spatialFDerivHolderL u‖)`
with `C_op` independent of `a, b, u, g`. -/
theorem exists_atlasPiece_op_bound (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) :
    ∃ (K_A C_op : ℝ), 0 ≤ K_A ∧ 0 < C_op ∧ ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
      (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            Λ hab u p = g p) →
      ‖euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
          (HolderSpace.const (-Λ)) (atlasInterior hn A u)‖ ≤
        C_op * (‖g‖ + ‖valueHolderL (by norm_num) u‖ + ‖spatialFDerivHolderL (by norm_num) u‖) ∧
      ∀ m : Fin A.numCharts,
        ∃ a_m : Fin n → Fin n →
            HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
          IsUniformlyParabolic a_m (1 / 2) 3 ∧ (∀ i j, ‖a_m i j‖ ≤ K_A) ∧
          ‖euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a_m 0
              (HolderSpace.const (-Λ)) (atlasBoundary hn A m u hu_neu)‖ ≤
            C_op * (‖g‖ + ‖valueHolderL (by norm_num) u‖ +
              ‖spatialFDerivHolderL (by norm_num) u‖) := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hk_cd : ContDiff ℝ 1 k := (hasLocalizedCylDrift_iff.mp hk).2.1
  have hk_R : (0 : ℝ) ≤ x₀ := (hasLocalizedCylDrift_iff.mp hk).1.le
  obtain ⟨K_A, hKA_nn, hA_met⟩ := exists_cylMetricHolder hn hα A
  obtain ⟨K_k, hKk_nn, hK_k_all⟩ := exists_norm_cylDriftField_le hn0 A hk_cd hk_R
  have hK_k : ∀ {t₀ t₁ : ℝ} (i : Fin n), ‖cylDriftField hn0 A hk_cd hk_R hα t₀ t₁ i‖ ≤ K_k :=
    fun i ↦ hK_k_all hα i
  obtain ⟨K_d, hKd_nn, hK_d_all⟩ := exists_cylChartDriftHolder hn A
  have hK_d : ∀ {t₀ t₁ : ℝ} (m : Fin A.numCharts) (i : Fin n),
      ∃ d : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ,
        (∀ p, d p = cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space)) ∧
        ‖d‖ ≤ K_d := fun m i ↦ hK_d_all hα m i
  let C_ψ0 : ℝ := ‖ckHolder2OfCrossSupport hn0 hα A.contDiff_psi0 A.hasCompactSupport_psi0‖
  let B₀ : ℝ := 24 * C_ψ0 + 24 * C_ψ0 * (n : ℝ) * K_k + 48 * (n : ℝ) * C_ψ0
  have hB_ex := fun m : Fin A.numCharts ↦
    exists_atlasBoundary_op_bound_one hn A hk_cd hk_R hKk_nn hKd_nn hA_met hK_k hK_d Λ m
  let B_m : Fin A.numCharts → ℝ := fun m ↦ (hB_ex m).choose
  have hBm_nn : ∀ m, 0 ≤ B_m m := fun m ↦ (hB_ex m).choose_spec.1
  let C_op : ℝ := 1 + B₀ + ∑ m : Fin A.numCharts, B_m m
  have hCop_pos : 0 < C_op := by
    have hs : 0 ≤ ∑ m : Fin A.numCharts, B_m m := Finset.sum_nonneg fun m _ ↦ hBm_nn m
    dsimp only [C_op, B₀]; positivity
  refine ⟨K_A, C_op, hKA_nn, hCop_pos, fun {a b} {hab} u hu_neu g hpde ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · let ψ₀_par := parabolicC2OfCrossSupport hn0 hα hab A.contDiff_psi0 A.hasCompactSupport_psi0
    let RHS₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
      mulHolderL (valueHolderL hα ψ₀_par)
        (g + ∑ i : Fin n,
          mulHolderL (cylDriftField hn0 A hk_cd hk_R hα a b i) (partialDerivHolderL hα i u)) +
      heatCommutatorL hα ψ₀_par u
    have hP0_eq : euclideanParabolicOperatorL hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
        (HolderSpace.const (-Λ)) (atlasInterior hn A u) = RHS₀ := by
      ext p
      have hleib := heat_mul_eq_mul_heat_add_heatCommutatorL hα ψ₀_par u
        (timeDerivL_parabolicC2OfCrossSupport hn0 hα hab A.contDiff_psi0 A.hasCompactSupport_psi0)
        Λ p
      have hat : atlasInterior hn A u =
          ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα
            ψ₀_par u) := by
        ext q
        rw [atlasInterior_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply]
        simp [ψ₀_par, parabolicC2OfCrossSupport_apply]
      rw [hat, hleib]
      dsimp only [RHS₀]
      rw [HolderSpace.add_apply, mulHolderL_apply, valueHolderL_apply]
      congr 1
      by_cases hψ0 : A.psi0
          (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) = 0
      · simp [ψ₀_par, hψ0]
      · have hp_cl : (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈
            closure (cylDomain Ω) := by
          rw [closure_cylDomain hn0]
          exact subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0))
        have hg_p := hpde p hp_cl
        rw [cylParabolicOpL_eq_euclidean, euclideanParabolicOperatorL_apply] at hg_p
        rw [euclideanParabolicOperatorL_apply]
        simp only [HolderSpace.add_apply, HolderSpace.sum_apply, mulHolderL_apply,
          partialDerivHolderL_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero]
        congr 1; linarith
    rw [hP0_eq]
    have hψ0_norm : ‖ψ₀_par‖ ≤ C_ψ0 := by
      dsimp only [ψ₀_par, C_ψ0]; exact norm_parabolicC2OfCrossSupport_le hn0 hα hab _ _
    have hsum_le : ‖RHS₀‖ ≤ B₀ * (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) :=
      norm_heatProdRHS_le hn0 A hk_cd hk_R (C_ψ := C_ψ0) hKk_nn (norm_nonneg _)
        (fun i ↦ hK_k i) ψ₀_par u hψ0_norm g
    have hB0_le : B₀ ≤ C_op := by
      have hs : 0 ≤ ∑ m : Fin A.numCharts, B_m m := Finset.sum_nonneg fun m _ ↦ hBm_nn m
      dsimp only [C_op]; linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hB0_le (by positivity))
  · obtain ⟨a_m, ha_up, ha_K, hbd⟩ := (hB_ex m).choose_spec.2 u hu_neu g hpde
    refine ⟨a_m, ha_up, ha_K, ?_⟩
    have hBm_le : B_m m ≤ C_op := by
      have hsing := Finset.single_le_sum (fun j _ ↦ hBm_nn j) (Finset.mem_univ m)
      have hB0_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
      dsimp only [C_op]; linarith
    exact hbd.trans (mul_le_mul_of_nonneg_right hBm_le (by positivity))

end AtlasPullbackPDE

/-! ### Horizon-independent global atlas Schauder and interior nonlinear smoothing -/

section GlobalSchauderAndSmoothing

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

private lemma idMatrix_isUniformlyParabolic (a b : ℝ) :
    IsUniformlyParabolic
      (fun i j : Fin n ↦ HolderSpace.const (α := (1 / 2 : ℝ≥0))
        (X := slab (E := EuclideanSpace ℝ (Fin n)) a b)
        ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) (1 / 2) 3 := by
  rw [isUniformlyParabolic_iff]
  refine ⟨by norm_num, fun p ξ ↦ ?_⟩
  have hq : (Matrix.of fun i j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j).toQuadraticForm' ξ =
      ‖ξ‖ ^ 2 := by
    simp only [Matrix.toQuadraticForm'_apply, Matrix.of_apply, Matrix.one_apply, Matrix.mulVec,
      dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [HolderSpace.const_apply]; rw [hq]
  constructor <;> nlinarith only [sq_nonneg ‖ξ‖]

/-- **Horizon-independent global parabolic Schauder estimate on the smooth cylinder**: for every
canonical Neumann solution `u = reconstructAtlas u` of `cylParabolicOpL Λ u = g` on
`closure (cylDomain Ω) × [a, b]`, `‖u‖ ≤ C_s * (‖g‖ + ‖u.spatialTrace a‖ + ‖valueL u‖)` with `C_s`
independent of `a, b, u, g`. -/
theorem exists_global_atlas_schauder (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
      (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ),
      reconstructAtlas hn A u hu_neu = u →
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            Λ hab u p = g p) →
      ‖u‖ ≤ C_s * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) := by
  have hα₀ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := hα₁.le
  obtain ⟨C_rec, hC_rec_pos, hrec⟩ := exists_norm_reconstructAtlas_le hn A
  obtain ⟨C_p, hC_p_pos, hpieces⟩ := exists_norm_atlasPieces_and_trace_le hn A
  obtain ⟨K_A, C_op, hKA_nn, hCop_pos, hop⟩ := exists_atlasPiece_op_bound hn A hk Λ
  let K_tot : ℝ := max (max K_A 1) |Λ|
  have hKtot_nn : 0 ≤ K_tot := le_trans (abs_nonneg Λ) (le_max_right _ _)
  obtain ⟨C_g, hCg_pos, hglobal⟩ :=
    open PaperLib.Analysis.ParabolicCauchyRegularity in
    exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global
      (ι := Fin n) hα₀ hα₁ (lam := 1 / 2) (Lam := 3) (K := K_tot) (by norm_num) hKtot_nn
  let C₁ : ℝ := C_rec * ((1 + (A.numCharts : ℝ)) * (C_g * (C_op + C_p + 1)))
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨C_int, hint⟩ := exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le
    (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα₁ (η := 1 / (2 * C₁)) (by positivity)
  let C_s : ℝ := 2 * C₁ * (1 + max C_int 0)
  have hCs_pos : 0 < C_s := by positivity
  refine ⟨C_s, hCs_pos, fun {a b} {hab} u hu_neu g hcan hpde ↦ ?_⟩
  obtain ⟨hP0, hPm⟩ := hop u hu_neu g hpde
  have ha_id_up := idMatrix_isUniformlyParabolic (n := n) a b
  have ha_id_K : ∀ i j : Fin n,
      ‖HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := slab (E := EuclideanSpace ℝ (Fin n)) a b)
        ((1 : Matrix (Fin n) (Fin n) ℝ) i j)‖ ≤ K_tot := fun i j ↦
    (HolderSpace.norm_const_le _).trans ((by rw [Matrix.one_apply]; split_ifs <;> simp :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖ ≤ 1).trans
        ((le_max_right K_A 1).trans (le_max_left _ _)))
  have hc_K : ‖HolderSpace.const (α := (1 / 2 : ℝ≥0))
      (X := slab (E := EuclideanSpace ℝ (Fin n)) a b) (-Λ)‖ ≤ K_tot := by
    refine (HolderSpace.norm_const_le _).trans ?_
    rw [norm_neg, Real.norm_eq_abs]; exact le_max_right _ _
  have hu_bdd : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → |u p| ≤ ‖valueL u‖ := fun p _ ↦ by
    rw [← Real.norm_eq_abs]
    exact (valueL u).norm_coe_le_norm p
  have hV0_val : ‖valueL (atlasInterior hn A u)‖ ≤ ‖valueL u‖ :=
    norm_valueL_atlasInterior_le hn A u (norm_nonneg _) hu_bdd
  have hV0_tr := ((hpieces u hu_neu).2.2 ⟨a, left_mem_Icc.mpr hab.le⟩).1
  have hV0_est : ‖atlasInterior hn A u‖ ≤ C_g * (C_op + C_p + 1) *
      (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
        (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) := by
    have h1 := hglobal hab _ 0 (HolderSpace.const (-Λ)) ha_id_up ha_id_K
      (fun _ ↦ by simpa using hKtot_nn) hc_K (atlasInterior hn A u)
    have hP0' : ‖euclideanParabolicOperatorL hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
        (HolderSpace.const (-Λ)) (atlasInterior hn A u)‖ ≤
        C_op * (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := hP0
    have hsum_le : ‖euclideanParabolicOperatorL hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
        (HolderSpace.const (-Λ)) (atlasInterior hn A u)‖ +
        ‖(atlasInterior hn A u).spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ +
        ‖valueL (atlasInterior hn A u)‖ ≤
        (C_op + C_p + 1) * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
          (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) := by
      nlinarith only [hP0', hV0_tr, hV0_val, hCop_pos, hC_p_pos, norm_nonneg g,
        norm_nonneg (u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩), norm_nonneg (valueL u),
        norm_nonneg (valueHolderL hα u), norm_nonneg (spatialFDerivHolderL hα u)]
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le hCg_pos.le)
  have hVm_est : ∀ m : Fin A.numCharts, ‖atlasBoundary hn A m u hu_neu‖ ≤
      C_g * (C_op + C_p + 1) *
        (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
          (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) := fun m ↦ by
    obtain ⟨a_m, ha_m_up, ha_m_K, hPm_bound⟩ := hPm m
    have h1 := hglobal hab a_m 0 (HolderSpace.const (-Λ)) ha_m_up
      (fun i j ↦ (ha_m_K i j).trans ((le_max_left K_A 1).trans (le_max_left _ _)))
      (fun _ ↦ by simpa using hKtot_nn) hc_K (atlasBoundary hn A m u hu_neu)
    have hPm' : ‖euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
        (atlasBoundary hn A m u hu_neu)‖ ≤
        C_op * (‖g‖ + ‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := hPm_bound
    have hVm_val : ‖valueL (atlasBoundary hn A m u hu_neu)‖ ≤ ‖valueL u‖ :=
      norm_valueL_atlasBoundary_le hn A m u hu_neu (norm_nonneg _) hu_bdd
    have hVm_tr := ((hpieces u hu_neu).2.2 ⟨a, left_mem_Icc.mpr hab.le⟩).2.1 m
    have hsum_le : ‖euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
        (atlasBoundary hn A m u hu_neu)‖ +
        ‖(atlasBoundary hn A m u hu_neu).spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ +
        ‖valueL (atlasBoundary hn A m u hu_neu)‖ ≤
        (C_op + C_p + 1) * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
          (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) := by
      nlinarith only [hPm', hVm_tr, hVm_val, hCop_pos, hC_p_pos, norm_nonneg g,
        norm_nonneg (u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩), norm_nonneg (valueL u),
        norm_nonneg (valueHolderL hα u), norm_nonneg (spatialFDerivHolderL hα u)]
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le hCg_pos.le)
  have hsum_m : ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m u hu_neu‖ ≤
      (A.numCharts : ℝ) * (C_g * (C_op + C_p + 1) *
        (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
          (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖))) := by
    calc _ ≤ ∑ _m : Fin A.numCharts, _ := Finset.sum_le_sum fun m _ ↦ hVm_est m
      _ = _ := by simp
  have hu_le : ‖u‖ ≤ C₁ * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
      (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)) := by
    have hru := hrec u hu_neu
    rw [hcan] at hru
    have htot : ‖atlasInterior hn A u‖ + ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m u hu_neu‖ ≤
        (1 + (A.numCharts : ℝ)) * (C_g * (C_op + C_p + 1) *
          (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖ +
            (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖))) := by
      linarith only [hV0_est, hsum_m]
    have hmul := mul_le_mul_of_nonneg_left htot hC_rec_pos.le
    dsimp only [C₁]
    linarith only [hru, hmul]
  have hi := hint u
  have hC1_int : C₁ * (1 / (2 * C₁) * ‖u‖ + C_int * ‖valueL u‖) =
      (1 / 2) * ‖u‖ + C₁ * C_int * ‖valueL u‖ := by
    field_simp [hC₁_pos.ne']
  have h1 : ‖u‖ ≤ C₁ * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) +
      ((1 / 2) * ‖u‖ + C₁ * C_int * ‖valueL u‖) := by
    have hmul := mul_le_mul_of_nonneg_left hi hC₁_pos.le
    rw [hC1_int] at hmul; linarith only [hu_le, hmul]
  have hCint_le : C₁ * C_int * ‖valueL u‖ ≤ C₁ * max C_int 0 * ‖valueL u‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left C_int 0) hC₁_pos.le) (norm_nonneg (valueL u))
  have hCint_nn : 0 ≤ max C_int 0 := le_max_right _ _
  have hhalf : (1 / 2) * ‖u‖ ≤ C₁ * (1 + max C_int 0) *
      (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) := by
    have hC1_nn : 0 ≤ C₁ * max C_int 0 := mul_nonneg hC₁_pos.le hCint_nn
    have h3 : C₁ * max C_int 0 * ‖valueL u‖ ≤
        C₁ * max C_int 0 * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) :=
      mul_le_mul_of_nonneg_left (by
        linarith only [norm_nonneg g, norm_nonneg (u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩)])
        hC1_nn
    have hring : C₁ * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) +
        C₁ * max C_int 0 * (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) =
        C₁ * (1 + max C_int 0) *
          (‖g‖ + ‖u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL u‖) := by ring
    linarith only [h1, hCint_le, h3, hring]
  dsimp only [C_s]; linarith only [hhalf]

private lemma norm_restrictL_congr_left {a b a₁ a₂ : ℝ} {hab : a < b}
    {ha₁ : a ≤ a₁} {ha₂ : a ≤ a₂} {h₁ : a₁ < b} {h₂ : a₂ < b} (heq : a₁ = a₂)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖restrictL ha₁ le_rfl h₁ u‖ = ‖restrictL ha₂ le_rfl h₂ u‖ := by
  subst heq; exact congrArg norm rfl

private lemma norm_restrictL_apply_le {a b a' b' : ℝ} {hab : a < b}
    (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖restrictL ha hb hab' u‖ ≤ ‖u‖ := by
  have h1 := (restrictL ha hb hab').le_opNorm u
  have h2 := norm_restrictL_le (α := (1 / 2 : ℝ≥0)) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (hab := hab) ha hb hab'
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
  linarith only [h1, h3]

private lemma mid_smoothing_bound {P g v d V C_op L_f M_f τ M_u : ℝ}
    (hCop : 0 ≤ C_op) (hLf : 0 ≤ L_f) (hMf : 0 ≤ M_f) (hτ : 0 ≤ τ) (hMu : 0 ≤ M_u)
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hP : P ≤ C_op * (g + v + d))
    (hg : g ≤ M_f + L_f * v) (hV : V ≤ M_u) :
    P + τ * V ≤ (C_op * (L_f + 1) + 1) * (M_f + (v + d) + τ * M_u) := by
  have h1 : g + v + d ≤ (L_f + 1) * (M_f + (v + d)) := by nlinarith only [hg, hMf, hLf, hd]
  have h2 : P ≤ (C_op * (L_f + 1)) * (M_f + (v + d)) :=
    hP.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hCop)
  have h3 : τ * V ≤ τ * M_u := mul_le_mul_of_nonneg_left hV hτ
  have h4 : 0 ≤ C_op * (L_f + 1) * (τ * M_u) := by positivity
  have hring : (C_op * (L_f + 1)) * (M_f + (v + d)) + τ * M_u +
      C_op * (L_f + 1) * (τ * M_u) + (M_f + (v + d)) =
      (C_op * (L_f + 1) + 1) * (M_f + (v + d) + τ * M_u) := by ring
  linarith only [h2, h3, h4, hMf, hv, hd, hring]

private lemma exists_interior_smoothing_step (hn : 2 ≤ n)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {M_f L_f : ℝ} (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) :
    ∃ A_0 B_0 : ℝ, 0 ≤ A_0 ∧ 0 < B_0 ∧ ∀ {t₀ t₁ : ℝ} (ht1 : t₀ + 1 < t₁)
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (by linarith))
      (hu_neu : ∀ t : Icc t₀ t₁, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
      (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ),
      reconstructAtlas hn A u hu_neu = u →
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          |u p| ≤ 1 ∧ cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            0 (by linarith) u p = g p) →
      (∀ {s : ℝ} (hs : t₀ ≤ s) (hst : s < t₁),
        ‖restrictHolderL hs le_rfl g‖ ≤
          M_f + L_f * ‖valueHolderL (by norm_num) (restrictL hs le_rfl hst u)‖) →
      ∀ {s r : ℝ} (hts : t₀ ≤ s), s < r → r ≤ t₀ + 1 →
        ∀ (hst1 : s < t₁) (hrt1 : r < t₁) (htr : t₀ ≤ r),
          ‖restrictL htr le_rfl hrt1 u‖ ≤
            (1 / 2) * ‖restrictL hts le_rfl hst1 u‖ + A_0 + B_0 * (r - s) ^ (-(5 : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hα₀ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := hα₁.le
  obtain ⟨C_rec, hC_rec_pos, hrec⟩ := exists_norm_reconstructAtlas_le hn A
  obtain ⟨K_A, C_op, hKA_nn, hCop_pos, hop⟩ := exists_atlasPiece_op_bound hn A hk 0
  let K_tot : ℝ := max K_A 1
  have hKtot_nn : 0 ≤ K_tot := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨C_sm, hCsm_pos, hsmooth⟩ :=
    exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL
      (ι := Fin n) hα₀ hα₁ (lam := 1 / 2) (Lam := 3) (K := K_tot) (by norm_num) hKtot_nn
  let C₂ : ℝ := C_rec * ((1 + (A.numCharts : ℝ)) * (C_sm * (C_op * (L_f + 1) + 1)))
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨C_int, hint⟩ := exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le
    (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα₁ (η := 1 / (2 * C₂)) (by positivity)
  let M_u : ℝ := 1 + (A.numCharts : ℝ)
  let A_0 : ℝ := C₂ * (M_f + max C_int 0 * M_u)
  let B_0 : ℝ := C₂ * M_u
  have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
  have hA0_nn : 0 ≤ A_0 := mul_nonneg hC₂_pos.le
    (add_nonneg hMf (mul_nonneg (le_max_right _ _) hMu_pos.le))
  refine ⟨A_0, B_0, hA0_nn, mul_pos hC₂_pos hMu_pos,
    fun {t₀ t₁} ht1 u hu_neu g hcan hpde hg_lip {s r} hts hsr hrt hst1 hrt1 htr ↦ ?_⟩
  have hu_val_le : ‖valueL u‖ ≤ M_u := by
    rw [← hcan]
    simpa [M_u] using norm_valueL_reconstructAtlas_le hn A u hu_neu zero_le_one
      fun p hp ↦ (hpde p hp).1
  let u_s := restrictL hts le_rfl hst1 u
  let u_r := restrictL htr le_rfl hrt1 u
  let g_s := restrictHolderL hts le_rfl g
  have hus_neu : ∀ t : Icc s t₁, HasHomogLateralNeumann Ω (fun x ↦ u_s (slabMk x t)) := fun t ↦ by
    have heq : (fun x ↦ u_s (slabMk x t)) = fun x ↦ u (slabMk x ⟨t, hts.trans t.2.1, t.2.2⟩) := by
      ext x; rw [restrictL_apply]; congr 1
      exact Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [time_slabMk]))
    rw [heq]; exact hu_neu ⟨t, hts.trans t.2.1, t.2.2⟩
  have hur_neu : ∀ t : Icc r t₁, HasHomogLateralNeumann Ω (fun x ↦ u_r (slabMk x t)) := fun t ↦ by
    have heq : (fun x ↦ u_r (slabMk x t)) = fun x ↦ u (slabMk x ⟨t, htr.trans t.2.1, t.2.2⟩) := by
      ext x; rw [restrictL_apply]; congr 1
      exact Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [time_slabMk]))
    rw [heq]; exact hu_neu ⟨t, htr.trans t.2.1, t.2.2⟩
  have hur_can : reconstructAtlas hn A u_r hur_neu = u_r := by
    have hr := restrictL_reconstructAtlas hn A htr le_rfl hrt1 u hu_neu hur_neu
    rw [hcan] at hr; exact hr.symm
  have hus_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s t₁,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL hn0 A (hasLocalizedCylDrift_iff.mp hk).2.1
          (hasLocalizedCylDrift_iff.mp hk).1.le hα 0 hst1 u_s p = g_s p := fun p hp ↦ by
    rw [cylParabolicOpL_restrictL hn0 A hk 0 hts le_rfl hst1 u p,
      (hpde _ hp).2, restrictHolderL_apply]
  obtain ⟨hP0, hPm⟩ := hop u_s hus_neu g_s hus_pde
  have hgs_le : ‖g_s‖ ≤ M_f + L_f * ‖valueHolderL hα u_s‖ := hg_lip hts hst1
  have hτ_pos : 0 < r - s := sub_pos.mpr hsr
  have hτ_le1 : r - s ≤ 1 := by linarith
  have hsτ_eq : s + (r - s) = r := by ring
  have hsτ1 : s + (r - s) < t₁ := by linarith
  have hres_sr : restrictL hsr.le le_rfl hrt1 u_s = u_r := by ext p; simp [u_s, u_r]
  have hpow_eq : -((2 + ((1 / 2 : ℝ≥0) : ℝ)) / (1 - ((1 / 2 : ℝ≥0) : ℝ))) = -(5 : ℝ) := by
    norm_num
  have ha_id_K : ∀ i j : Fin n,
      ‖HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := slab (E := EuclideanSpace ℝ (Fin n)) s t₁)
        ((1 : Matrix (Fin n) (Fin n) ℝ) i j)‖ ≤ K_tot := fun i j ↦
    (HolderSpace.norm_const_le _).trans ((by rw [Matrix.one_apply]; split_ifs <;> simp :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖ ≤ 1).trans (le_max_right K_A 1))
  have hb_zero : ∀ i : Fin n,
      ‖(0 : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) s t₁) ℝ) i‖ ≤
        K_tot := fun _ ↦ by rw [Pi.zero_apply, norm_zero]; exact hKtot_nn
  have hc_zero : ‖HolderSpace.const (α := (1 / 2 : ℝ≥0))
      (X := slab (E := EuclideanSpace ℝ (Fin n)) s t₁) (-(0 : ℝ))‖ ≤ K_tot :=
    (HolderSpace.norm_const_le _).trans (by rw [neg_zero, norm_zero]; exact hKtot_nn)
  have hus_val_cl : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s t₁,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → |u_s p| ≤ M_u := fun p _ ↦ by
    rw [← Real.norm_eq_abs, restrictL_apply]
    exact ((valueL u).norm_coe_le_norm _).trans hu_val_le
  have hrpow_nn : 0 ≤ (r - s) ^ (-(5 : ℝ)) := Real.rpow_nonneg hτ_pos.le _
  have hV0_r : ‖atlasInterior hn A u_r‖ ≤ C_sm * (C_op * (L_f + 1) + 1) *
      (M_f + (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
        (r - s) ^ (-(5 : ℝ)) * M_u) := by
    have hsm := hsmooth hτ_pos hτ_le1 hsτ1 (ht := hst1)
      _ 0 (HolderSpace.const (-(0 : ℝ))) (idMatrix_isUniformlyParabolic (n := n) s t₁) ha_id_K
      hb_zero hc_zero (atlasInterior hn A u_s)
    rw [hpow_eq] at hsm
    have hnorm_V0 : ‖atlasInterior hn A u_r‖ =
        ‖restrictL (le_add_of_nonneg_right hτ_pos.le) le_rfl hsτ1 (atlasInterior hn A u_s)‖ := by
      have hr1 : ‖restrictL hsr.le le_rfl hrt1 (atlasInterior hn A u_s)‖ =
          ‖atlasInterior hn A u_r‖ := by rw [restrictL_atlasInterior, hres_sr]
      have hceq := norm_restrictL_congr_left (ha₁ := hsr.le)
        (ha₂ := le_add_of_nonneg_right hτ_pos.le) (h₁ := hrt1) (h₂ := hsτ1) hsτ_eq.symm
        (atlasInterior hn A u_s)
      linarith only [hr1, hceq]
    have hmid := mid_smoothing_bound hCop_pos.le hLf hMf hrpow_nn hMu_pos.le (norm_nonneg _)
      (norm_nonneg _) hP0 hgs_le (norm_valueL_atlasInterior_le hn A u_s hMu_pos.le hus_val_cl)
    rw [hnorm_V0]
    exact hsm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmid hCsm_pos.le)
  have hVm_r : ∀ m : Fin A.numCharts, ‖atlasBoundary hn A m u_r hur_neu‖ ≤
      C_sm * (C_op * (L_f + 1) + 1) *
        (M_f + (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
          (r - s) ^ (-(5 : ℝ)) * M_u) := fun m ↦ by
    obtain ⟨a_m, ha_m_up, ha_m_K, hPm_bound⟩ := hPm m
    have hsm := hsmooth hτ_pos hτ_le1 hsτ1 (ht := hst1)
      a_m 0 (HolderSpace.const (-(0 : ℝ))) ha_m_up
      (fun i j ↦ (ha_m_K i j).trans (le_max_left K_A 1)) hb_zero hc_zero
      (atlasBoundary hn A m u_s hus_neu)
    rw [hpow_eq] at hsm
    have hnorm_Vm : ‖atlasBoundary hn A m u_r hur_neu‖ =
        ‖restrictL (le_add_of_nonneg_right hτ_pos.le) le_rfl hsτ1
          (atlasBoundary hn A m u_s hus_neu)‖ := by
      have hur_neu' : ∀ t : Icc r t₁,
          HasHomogLateralNeumann Ω (fun x ↦ restrictL hsr.le le_rfl hrt1 u_s (slabMk x t)) := by
        simpa [hres_sr] using hur_neu
      have hr1 : ‖restrictL hsr.le le_rfl hrt1 (atlasBoundary hn A m u_s hus_neu)‖ =
          ‖atlasBoundary hn A m u_r hur_neu‖ := by
        rw [restrictL_atlasBoundary hn A m hsr.le le_rfl hrt1 u_s hus_neu hur_neu']
        exact congrArg norm (by ext q; rw [atlasBoundary_apply, atlasBoundary_apply, hres_sr])
      have hceq := norm_restrictL_congr_left (ha₁ := hsr.le)
        (ha₂ := le_add_of_nonneg_right hτ_pos.le) (h₁ := hrt1) (h₂ := hsτ1) hsτ_eq.symm
        (atlasBoundary hn A m u_s hus_neu)
      linarith only [hr1, hceq]
    have hmid := mid_smoothing_bound hCop_pos.le hLf hMf hrpow_nn hMu_pos.le (norm_nonneg _)
      (norm_nonneg _) hPm_bound hgs_le
      (norm_valueL_atlasBoundary_le hn A m u_s hus_neu hMu_pos.le hus_val_cl)
    rw [hnorm_Vm]
    exact hsm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmid hCsm_pos.le)
  have hsum_m : ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m u_r hur_neu‖ ≤
      (A.numCharts : ℝ) * (C_sm * (C_op * (L_f + 1) + 1) *
        (M_f + (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
          (r - s) ^ (-(5 : ℝ)) * M_u)) :=
    (Finset.sum_le_sum fun m _ ↦ hVm_r m).trans_eq (by simp)
  have hur_le : ‖u_r‖ ≤ C₂ * (M_f + (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
      (r - s) ^ (-(5 : ℝ)) * M_u) := by
    have hru := hrec u_r hur_neu
    rw [hur_can] at hru
    have htot : ‖atlasInterior hn A u_r‖ +
        ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m u_r hur_neu‖ ≤
        (1 + (A.numCharts : ℝ)) * (C_sm * (C_op * (L_f + 1) + 1) *
          (M_f + (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
            (r - s) ^ (-(5 : ℝ)) * M_u)) := by linarith only [hV0_r, hsum_m]
    have hmul := mul_le_mul_of_nonneg_left htot hC_rec_pos.le
    dsimp only [C₂]; linarith only [hru, hmul]
  have hi := hint u_s
  have hus_val : ‖valueL u_s‖ ≤ M_u :=
    (BoundedContinuousFunction.norm_le hMu_pos.le).mpr fun p ↦ by
      change |u_s p| ≤ M_u; rw [← Real.norm_eq_abs, restrictL_apply]
      exact ((valueL u).norm_coe_le_norm _).trans hu_val_le
  have hC2_int : C₂ * (1 / (2 * C₂) * ‖u_s‖ + C_int * ‖valueL u_s‖) =
      (1 / 2) * ‖u_s‖ + C₂ * C_int * ‖valueL u_s‖ := by field_simp [hC₂_pos.ne']
  have hCint_bound : C₂ * C_int * ‖valueL u_s‖ ≤ C₂ * (max C_int 0 * M_u) := by
    have h1 : C_int * ‖valueL u_s‖ ≤ max C_int 0 * M_u :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hus_val (le_max_right _ _))
    exact (mul_assoc C₂ C_int _).symm ▸ mul_le_mul_of_nonneg_left h1 hC₂_pos.le
  have hmul_hi := mul_le_mul_of_nonneg_left hi hC₂_pos.le
  rw [hC2_int] at hmul_hi
  have hring_end : C₂ * (M_f + (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
      (r - s) ^ (-(5 : ℝ)) * M_u) = C₂ * M_f +
      C₂ * (‖valueHolderL hα u_s‖ + ‖spatialFDerivHolderL hα u_s‖) +
      B_0 * (r - s) ^ (-(5 : ℝ)) := by dsimp only [B_0]; ring
  have hA0_eq : A_0 = C₂ * M_f + C₂ * (max C_int 0 * M_u) := by dsimp only [A_0]; ring
  linarith only [hur_le, hmul_hi, hCint_bound, hring_end, hA0_eq]

/-- **Universal interior-in-time nonlinear atlas smoothing**: for any canonical Neumann solution
`u = reconstructAtlas u` on `[t₀, t₁]` (`t₀ + 1 < t₁`) of `cylParabolicOpL 0 u = g` satisfying
`|u| ≤ 1` on `closure (cylDomain Ω)` and the Lipschitz-type Hölder growth bound
`‖g|_{[s, t₁]}‖ ≤ M_f + L_f * ‖valueHolderL (u|_{[s, t₁]})‖`, the restricted norm
`‖restrictL [t₀ + 1, t₁] u‖` is bounded by a universal constant `C_univ` independent of
`t₀, t₁`, `u`, and `u.spatialTrace t₀`. -/
theorem exists_interior_nonlinear_atlas_smoothing (hn : 2 ≤ n)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {M_f L_f : ℝ} (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) :
    ∃ C_univ : ℝ, 0 < C_univ ∧ ∀ {t₀ t₁ : ℝ} (ht1 : t₀ + 1 < t₁)
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (by linarith))
      (hu_neu : ∀ t : Icc t₀ t₁, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
      (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ),
      reconstructAtlas hn A u hu_neu = u →
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          |u p| ≤ 1 ∧ cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            0 (by linarith) u p = g p) →
      (∀ {s : ℝ} (hs : t₀ ≤ s) (hst : s < t₁),
        ‖restrictHolderL hs le_rfl g‖ ≤
          M_f + L_f * ‖valueHolderL (by norm_num) (restrictL hs le_rfl hst u)‖) →
      ‖restrictL (by linarith : t₀ ≤ t₀ + 1) le_rfl ht1 u‖ ≤ C_univ := by
  obtain ⟨A_0, B_0, hA0_nn, hB0_pos, hstep⟩ := exists_interior_smoothing_step hn A hk hMf hLf
  obtain ⟨C_abs, hCabs_pos, habs_iter⟩ :=
    exists_apply_add_le_mul_add_mul_rpow_neg (δ := 1 / 2) (γ := 5)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C_abs * (A_0 + B_0), mul_pos hCabs_pos (by linarith only [hA0_nn, hB0_pos]),
    fun {t₀ t₁} ht1 u hu_neu g hcan hpde hg_lip ↦ ?_⟩
  have ht01 : t₀ < t₁ := by linarith
  let Φ : ℝ → ℝ := fun s ↦
    ‖restrictL (le_max_left t₀ (min s (t₀ + 1))) le_rfl
      (max_lt ht01 ((min_le_right s (t₀ + 1)).trans_lt ht1)) u‖
  have hΦ_bdd : ∃ M : ℝ, ∀ s ∈ Icc t₀ (t₀ + 1), Φ s ≤ M :=
    ⟨‖u‖, fun s _ ↦ norm_restrictL_apply_le _ _ _ u⟩
  have hΦ_step : ∀ s r, t₀ ≤ s → s < r → r ≤ t₀ + 1 →
      Φ r ≤ (1 / 2) * Φ s + A_0 + B_0 * (r - s) ^ (-(5 : ℝ)) := fun s r hts hsr hrt ↦ by
    have hst1 : s < t₁ := by linarith
    have hrt1 : r < t₁ := by linarith
    have htr : t₀ ≤ r := hts.trans hsr.le
    have hΦs_eq : Φ s = ‖restrictL hts le_rfl hst1 u‖ :=
      norm_restrictL_congr_left (by rw [min_eq_left (by linarith), max_eq_right hts]) u
    have hΦr_eq : Φ r = ‖restrictL htr le_rfl hrt1 u‖ :=
      norm_restrictL_congr_left (by rw [min_eq_left hrt, max_eq_right htr]) u
    rw [hΦs_eq, hΦr_eq]
    have hst := hstep ht1 u hu_neu g hcan hpde hg_lip hts hsr hrt hst1 hrt1 htr
    linarith only [hst]
  have hiter := habs_iter (Φ := Φ) (t₀ := t₀) (τ := 1) (A := A_0) (B := B_0)
    zero_lt_one hA0_nn hB0_pos.le hΦ_bdd hΦ_step
  rw [Real.one_rpow, mul_one] at hiter
  have hgoal := norm_restrictL_congr_left
    (ha₁ := (by linarith : t₀ ≤ t₀ + 1)) (ha₂ := le_max_left t₀ (min (t₀ + 1) (t₀ + 1)))
    (h₁ := ht1) (h₂ := max_lt ht01 ((min_le_right (t₀ + 1) (t₀ + 1)).trans_lt ht1))
    (by rw [min_self, max_eq_right (by linarith)]) u
  dsimp only [Φ] at hiter; linarith only [hgoal, hiter]

end GlobalSchauderAndSmoothing

end TauCeti.PDE

end
end
