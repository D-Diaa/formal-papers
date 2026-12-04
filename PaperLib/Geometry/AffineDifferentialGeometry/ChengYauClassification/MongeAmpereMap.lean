module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.LinearOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Nonlinear Cheng–Yau Monge–Ampère Operator on Weighted Hölder Spaces

This file constructs the nonlinear Cheng–Yau Monge–Ampère operator on the Banach spaces
`WeightedC2Alpha D r₀` and `WeightedC0Alpha D r₀` over a smooth strictly convex bounded domain
`D : SmoothStrictlyConvexDomain n` with a uniform Blaschke chart radius `r₀`, and proves its
strict Fréchet differentiability at every admissible weight:

- `TauCeti.logF₀Weighted`: the background datum `log (D.F₀)` as an element of
  `WeightedC0Alpha D r₀`.
- `TauCeti.mongeAmpereMap`: the nonlinear map sending an admissible weight `v : WeightedC2Alpha D
r₀`
  to `-log ((-u_v)^{n+2} det(D² u_v)) ∈ WeightedC0Alpha D r₀` (and `0` outside the open admissible
  set).
- `TauCeti.mongeAmpereMap_eq_iff`: equivalence between `mongeAmpereMap D hr₀ v = -(1 - t) •
  logF₀Weighted D r₀` and the continuity-method Monge–Ampère PDE `(-u_v)^{n+2} det(D² u_v) =
  (D.F₀)^{1 - t}`.
- `TauCeti.hasStrictFDerivAt_mongeAmpereMap`: at every admissible `v₀`, `mongeAmpereMap D hr₀` has
  strict Fréchet derivative `linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1))`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix Matrix.Norms.Operator NNReal Real

namespace TauCeti

section LogDetCalculus

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Nonlinear remainder `M ↦ log det (I + M) - tr M` on endomorphisms of `ℝⁿ`. -/
def logDetSubTrace (M : E →L[ℝ] E) : ℝ :=
  Real.log (ContinuousLinearMap.id ℝ E + M).det - LinearMap.trace ℝ E M.toLinearMap

@[simp]
lemma logDetSubTrace_def (M : E →L[ℝ] E) :
    logDetSubTrace M =
      Real.log (ContinuousLinearMap.id ℝ E + M).det - LinearMap.trace ℝ E M.toLinearMap := rfl

private lemma isUnit_id_add_of_norm_lt_one {M : E →L[ℝ] E} (hM : ‖M‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℝ E + M) := by
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ E + M).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hv_eq : M v = -v := by
      have h1 : v + M v = 0 := by simpa using hv
      exact eq_neg_of_add_eq_zero_right h1
    have hnorm : ‖v‖ ≤ ‖M‖ * ‖v‖ := by
      calc ‖v‖ = ‖-v‖ := (norm_neg v).symm
        _ = ‖M v‖ := by rw [← hv_eq]
        _ ≤ ‖M‖ * ‖v‖ := M.le_opNorm v
    nlinarith
  let eC : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (ContinuousLinearMap.id ℝ E + M).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨⟨ContinuousLinearMap.id ℝ E + M, eC.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext fun v ↦ eC.apply_symm_apply v,
    ContinuousLinearMap.ext fun v ↦ eC.symm_apply_apply v⟩, rfl⟩

private lemma det_id_add_pos_of_norm_lt_one {M : E →L[ℝ] E} (hM : ‖M‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + M).det := by
  let γ : ℝ → ℝ := fun t ↦ (ContinuousLinearMap.id ℝ E + t • M).det
  have hcont : Continuous γ :=
    (ContinuousLinearMap.contDiff_det (r := 1)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : γ 0 = 1 := by simp [γ, ContinuousLinearMap.det]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht ↦ by
    have hnorm : ‖t • M‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖M‖ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg M)
        _ = ‖M‖ := one_mul _
        _ < 1 := hM
    have hU := isUnit_id_add_of_norm_lt_one hnorm
    obtain ⟨u, hu⟩ := hU
    have hlin : IsUnit (ContinuousLinearMap.id ℝ E + t • M).toLinearMap := by
      refine ⟨⟨(ContinuousLinearMap.id ℝ E + t • M).toLinearMap, u.inv.toLinearMap, ?_, ?_⟩, rfl⟩
      · change (ContinuousLinearMap.id ℝ E + t • M).toLinearMap.comp u.inv.toLinearMap = _
        rw [← ContinuousLinearMap.toLinearMap_comp, ← hu]
        change (u.val * u.inv).toLinearMap = 1
        rw [u.val_inv]; rfl
      · change u.inv.toLinearMap.comp (ContinuousLinearMap.id ℝ E + t • M).toLinearMap = _
        rw [← ContinuousLinearMap.toLinearMap_comp, ← hu]
        change (u.inv * u.val).toLinearMap = 1
        rw [u.inv_val]; rfl
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hlin).ne_zero
  by_contra hle
  push Not at hle
  have hzero_mem : (0 : ℝ) ∈ Icc (γ 1) (γ 0) := ⟨by simpa [γ] using hle, by linarith⟩
  obtain ⟨t, ht, hγt⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn hzero_mem
  exact hne t ht hγt

private lemma hasFDerivAt_det_id :
    HasFDerivAt (fun A : E →L[ℝ] E ↦ A.det)
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
      (ContinuousLinearMap.id ℝ E) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let toMat : (E →L[ℝ] E) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E))).toContinuousLinearMap
  have hdet_eq : (fun A : E →L[ℝ] E ↦ A.det) = Matrix.det ∘ toMat := by
    ext A
    change LinearMap.det A.toLinearMap = (LinearMap.toMatrix b b A.toLinearMap).det
    exact (LinearMap.det_toMatrix b A.toLinearMap).symm
  have h1 : toMat (ContinuousLinearMap.id ℝ E) = 1 := by
    ext i j
    simp [toMat, b, LinearMap.toMatrix_apply, Matrix.one_apply]
  have hmat : HasFDerivAt (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
      ⟨Matrix.traceLinearMap (Fin n) ℝ ℝ, continuous_id.matrix_trace⟩
      (toMat (ContinuousLinearMap.id ℝ E)) := by
    rw [h1]; exact Matrix.hasFDerivAt_det_one
  rw [hdet_eq]
  refine (hmat.comp (ContinuousLinearMap.id ℝ E) toMat.hasFDerivAt).congr_fderiv ?_
  ext H
  change Matrix.trace (LinearMap.toMatrix b b H.toLinearMap) = LinearMap.trace ℝ E H.toLinearMap
  exact (LinearMap.trace_eq_matrix_trace ℝ b H.toLinearMap).symm

private lemma contDiffOn_logDetSubTrace :
    ContDiffOn ℝ 2 (logDetSubTrace (n := n)) (ball (0 : E →L[ℝ] E) 1) := by
  intro M hM
  have hMlt : ‖M‖ < 1 := by simpa [Metric.mem_ball] using hM
  have hdet_cd : ContDiffAt ℝ 2 (fun A : E →L[ℝ] E ↦ (ContinuousLinearMap.id ℝ E + A).det) M :=
    (ContinuousLinearMap.contDiff_det (r := 2)).contDiffAt.comp M
      (contDiffAt_const.add contDiffAt_id)
  have hlog : ContDiffAt ℝ 2
      (fun A : E →L[ℝ] E ↦ Real.log (ContinuousLinearMap.id ℝ E + A).det) M :=
    hdet_cd.log (det_id_add_pos_of_norm_lt_one hMlt).ne'
  have htr : ContDiffAt ℝ 2 (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap) M :=
    (((LinearMap.trace ℝ E).comp
      (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap.contDiff.of_le le_top).contDiffAt
  exact (hlog.sub htr).contDiffWithinAt

private lemma fderiv_logDetSubTrace_zero :
    fderiv ℝ (logDetSubTrace (n := n)) 0 = 0 := by
  have hshift : HasFDerivAt (fun A : E →L[ℝ] E ↦ ContinuousLinearMap.id ℝ E + A)
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) 0 :=
    (hasFDerivAt_id (0 : E →L[ℝ] E)).const_add (ContinuousLinearMap.id ℝ E)
  have hdet : HasFDerivAt (fun A : E →L[ℝ] E ↦ (ContinuousLinearMap.id ℝ E + A).det)
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap 0 := by
    have h : HasFDerivAt (fun A : E →L[ℝ] E ↦ A.det)
        ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
        (ContinuousLinearMap.id ℝ E + 0) := by
      simpa using hasFDerivAt_det_id (n := n)
    have hcomp := h.comp (0 : E →L[ℝ] E) hshift
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  have hdet0 : (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] E)).det = 1 := by
    simp [ContinuousLinearMap.det]
  have hlog : HasFDerivAt (fun A : E →L[ℝ] E ↦ Real.log (ContinuousLinearMap.id ℝ E + A).det)
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap 0 := by
    have h1 := (Real.hasDerivAt_log (by rw [hdet0]; exact one_ne_zero)).comp_hasFDerivAt 0 hdet
    simpa [Function.comp_def, ContinuousLinearMap.det] using h1
  have htr : HasFDerivAt (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap)
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap 0 :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap.hasFDerivAt
  have hsub := hlog.sub htr
  have heq : logDetSubTrace (n := n) =
      (fun A : E →L[ℝ] E ↦ Real.log (ContinuousLinearMap.id ℝ E + A).det) -
        (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap) := rfl
  rw [heq]
  simpa [sub_self] using hsub.fderiv

lemma exists_logDetSubTrace_quad_bound (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 / 2 →
      ∀ M₁ M₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ‖M₁‖ ≤ r → ‖M₂‖ ≤ r →
        |logDetSubTrace M₁| ≤ K * ‖M₁‖ ^ 2 ∧
        |logDetSubTrace M₁ - logDetSubTrace M₂| ≤ K * r * ‖M₁ - M₂‖ := by
  let F := EuclideanSpace ℝ (Fin n)
  have hsub : closedBall (0 : F →L[ℝ] F) (1 / 2) ⊆ ball (0 : F →L[ℝ] F) 1 :=
    closedBall_subset_ball (by norm_num)
  have hcd_at : ∀ M ∈ closedBall (0 : F →L[ℝ] F) (1 / 2),
      ContDiffAt ℝ 2 (logDetSubTrace (n := n)) M := fun M hM ↦
    contDiffOn_logDetSubTrace.contDiffAt (isOpen_ball.mem_nhds (hsub hM))
  have hcont2 : ContinuousOn (fun M : F →L[ℝ] F ↦ ‖fderiv ℝ (fderiv ℝ logDetSubTrace) M‖)
      (closedBall 0 (1 / 2)) := fun M hM ↦
    ((((hcd_at M hM).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.norm).continuousWithinAt
  have hne : (closedBall (0 : F →L[ℝ] F) (1 / 2)).Nonempty :=
    ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨M_max, hM_max, hmax⟩ := (isCompact_closedBall (0 : F →L[ℝ] F) (1 / 2)).exists_isMaxOn
    hne hcont2
  set K : ℝ := ‖fderiv ℝ (fderiv ℝ logDetSubTrace) M_max‖
  have hK : 0 ≤ K := norm_nonneg _
  have hdf_bnd : ∀ M ∈ closedBall (0 : F →L[ℝ] F) (1 / 2),
      ‖fderiv ℝ logDetSubTrace M‖ ≤ K * ‖M‖ := fun M hM ↦ by
    have hdiff1 : ∀ X ∈ closedBall (0 : F →L[ℝ] F) (1 / 2),
        DifferentiableAt ℝ (fderiv ℝ logDetSubTrace) X := fun X hX ↦
      ((hcd_at X hX).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hmv := (convex_closedBall (0 : F →L[ℝ] F) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
      hdiff1 (fun X hX ↦ hmax hX) (mem_closedBall_self (by norm_num)) hM
    simpa [fderiv_logDetSubTrace_zero] using hmv
  refine ⟨K, hK, fun {r} hr hr12 M₁ M₂ hM₁ hM₂ ↦ ?_⟩
  have hlip : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 / 2 → ∀ A B : F →L[ℝ] F, ‖A‖ ≤ s → ‖B‖ ≤ s →
      |logDetSubTrace A - logDetSubTrace B| ≤ K * s * ‖A - B‖ := fun {s} hs hs12 A B hA hB ↦ by
    have hs_sub : closedBall (0 : F →L[ℝ] F) s ⊆ closedBall (0 : F →L[ℝ] F) (1 / 2) :=
      closedBall_subset_closedBall hs12
    have hdiff0 : ∀ X ∈ closedBall (0 : F →L[ℝ] F) s,
        DifferentiableAt ℝ (logDetSubTrace (n := n)) X := fun X hX ↦
      (hcd_at X (hs_sub hX)).differentiableAt (by norm_num)
    have hdf_s : ∀ X ∈ closedBall (0 : F →L[ℝ] F) s,
        ‖fderiv ℝ (logDetSubTrace (n := n)) X‖ ≤ K * s := fun X hX ↦ by
      have hXn : ‖X‖ ≤ s := by simpa [Metric.mem_closedBall] using hX
      exact (hdf_bnd X (hs_sub hX)).trans (mul_le_mul_of_nonneg_left hXn hK)
    have hmv := (convex_closedBall (0 : F →L[ℝ] F) s).norm_image_sub_le_of_norm_fderiv_le
      hdiff0 hdf_s (by simpa [Metric.mem_closedBall] using hB)
      (by simpa [Metric.mem_closedBall] using hA)
    simpa [Real.norm_eq_abs] using hmv
  refine ⟨?_, hlip hr hr12 M₁ M₂ hM₁ hM₂⟩
  have h1 := hlip (norm_nonneg M₁) (hM₁.trans hr12) M₁ 0 le_rfl (by simp)
  have h0 : logDetSubTrace (0 : F →L[ℝ] F) = 0 := by
    simp [logDetSubTrace, ContinuousLinearMap.det]
  rw [h0, sub_zero, sub_zero] at h1
  simpa [sq, mul_assoc] using h1

/-- Rank-one trace identity `tr (A ∘ (⟪a, ·⟫ • b)) = ⟪a, A b⟫`. -/
lemma trace_comp_smulRight (A : E →L[ℝ] E) (a b : E) :
    LinearMap.trace ℝ E ((A ∘L (InnerProductSpace.toDual ℝ E a).smulRight b).toLinearMap) =
      ⟪a, A b⟫_ℝ := by
  rw [trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace]
  simp only [Matrix.diag_apply, coordMatrix_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    map_smul, inner_smul_left, RCLike.conj_to_real]
  have hterm : ∀ i : Fin n,
      ⟪a, EuclideanSpace.single i (1 : ℝ)⟫_ℝ * ⟪A b, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        a i * (A b) i := fun i ↦ by
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp
  simp_rw [hterm]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Determinant is globally Lipschitz on every closed ball of endomorphisms. -/
private lemma exists_det_lipschitz_on_closedBall (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ‖A‖ ≤ R → ‖B‖ ≤ R → |A.det - B.det| ≤ L * ‖A - B‖ := by
  let F := EuclideanSpace ℝ (Fin n)
  have hcd : ContDiff ℝ 1 (fun A : F →L[ℝ] F ↦ A.det) :=
    ContinuousLinearMap.contDiff_det (r := 1)
  have hcont : ContinuousOn (fun A : F →L[ℝ] F ↦ ‖fderiv ℝ (fun X : F →L[ℝ] F ↦ X.det) A‖)
      (closedBall 0 R) :=
    ((hcd.continuous_fderiv one_ne_zero).norm).continuousOn
  obtain ⟨A_max, _, hmax⟩ := (isCompact_closedBall (0 : F →L[ℝ] F) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR⟩ hcont
  refine ⟨‖fderiv ℝ (fun X : F →L[ℝ] F ↦ X.det) A_max‖, norm_nonneg _, fun A B hA hB ↦ ?_⟩
  have hmv := (convex_closedBall (0 : F →L[ℝ] F) R).norm_image_sub_le_of_norm_fderiv_le
    (fun X _ ↦ (hcd.differentiable one_ne_zero).differentiableAt)
    (fun X hX ↦ hmax hX)
    (by simpa [Metric.mem_closedBall] using hB)
    (by simpa [Metric.mem_closedBall] using hA)
  simpa [Real.norm_eq_abs] using hmv

end LogDetCalculus

section MongeAmpereOperator

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Uniform bound on `log (D.F₀)` and its `C^{0,1/2}` chart seminorm on `closedBall 0 r₀.val`. -/
lemma logF₀_weighted_bounded (r₀ : D.ChartRadius) :
    ∃ M : ℝ, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val,
        |@ite _ (D.chartMap x₀ y ∈ D.domain) (Classical.propDecidable _)
          (Real.log (D.F₀ (D.chartMap x₀ y))) 0| ≤ M) ∧
      HolderOnWith M.toNNReal weightedAlpha
        ((fun x ↦ @ite _ (x ∈ D.domain) (Classical.propDecidable _) (Real.log (D.F₀ x)) 0) ∘
          D.chartMap x₀)
        (closedBall (0 : E) r₀.val) := by
  obtain ⟨U, F_ext, c_F, C_F, hU_open, hU_sub, hF_smooth, hc_F, hF_eq, hF_bnd⟩ :=
    D.exists_F₀_smooth_and_bounds
  let g : E → ℝ := fun x ↦ Real.log (F_ext x)
  have hg_cd : ∀ x ∈ closure D.domain, ContDiffAt ℝ 1 g x := fun x hx ↦
    ((hF_smooth.contDiffAt (hU_open.mem_nhds (hU_sub hx))).of_le (by simp)).log
      (lt_of_lt_of_le hc_F (hF_bnd x hx).1).ne'
  have hcont_df : ContinuousOn (fun x ↦ ‖fderiv ℝ g x‖) (closure D.domain) := fun x hx ↦
    (((hg_cd x hx).fderiv_right (m := 0) le_rfl).continuousAt.norm).continuousWithinAt
  obtain ⟨x_max, _, hmax_df⟩ := D.isCompact_closure_domain.exists_isMaxOn
    (D.nonempty.mono subset_closure) hcont_df
  set M_df : ℝ := ‖fderiv ℝ g x_max‖
  have hMdf : 0 ≤ M_df := norm_nonneg _
  set M_val : ℝ := max |Real.log c_F| |Real.log C_F|
  set C_S : ℝ := Real.sqrt (2 * D.maxNegRho / D.c₀)
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  set M_ho : ℝ := M_df * C_S * d_r
  set M : ℝ := max M_val M_ho
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  refine ⟨M, fun x₀ hx₀ ↦ ?_⟩
  have hpt : ∀ y ∈ closedBall (0 : E) r₀.val,
      |@ite _ (D.chartMap x₀ y ∈ D.domain) (Classical.propDecidable _)
        (Real.log (D.F₀ (D.chartMap x₀ y))) 0| ≤ M := fun y hy ↦ by
    have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    simp only [hx, ↓reduceIte]
    have hcl : D.chartMap x₀ y ∈ closure D.domain := subset_closure hx
    rw [← hF_eq _ hx]
    have hlo : Real.log c_F ≤ Real.log (F_ext (D.chartMap x₀ y)) :=
      Real.log_le_log hc_F (hF_bnd _ hcl).1
    have hhi : Real.log (F_ext (D.chartMap x₀ y)) ≤ Real.log C_F :=
      Real.log_le_log (lt_of_lt_of_le hc_F (hF_bnd _ hcl).1) (hF_bnd _ hcl).2
    have habs : |Real.log (F_ext (D.chartMap x₀ y))| ≤ M_val := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log c_F), le_max_left |Real.log c_F| |Real.log C_F|]
      · linarith [le_abs_self (Real.log C_F), le_max_right |Real.log c_F| |Real.log C_F|]
    exact habs.trans (le_max_left _ _)
  have hg_diff : ∀ y ∈ closedBall (0 : E) r₀.val, DifferentiableAt ℝ (g ∘ D.chartMap x₀) y :=
    fun y hy ↦
      ((hg_cd _ (subset_closure (r₀.mapsTo x₀ hx₀ (hsub hy)))).differentiableAt one_ne_zero).comp y
        ((D.contDiff_chartMap x₀).contDiffAt.differentiableAt (by simp))
  have hg_df : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖fderiv ℝ (g ∘ D.chartMap x₀) y‖ ≤ M_df * C_S := fun y hy ↦ by
    have hcl : D.chartMap x₀ y ∈ closure D.domain := subset_closure (r₀.mapsTo x₀ hx₀ (hsub hy))
    have hcomp := ((hg_cd _ hcl).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (((D.chartInvSqrt x₀).hasFDerivAt (x := y)).const_add x₀)
    have hfeq : fderiv ℝ (g ∘ D.chartMap x₀) y =
        (fderiv ℝ g (D.chartMap x₀ y)).comp (D.chartInvSqrt x₀) := hcomp.fderiv
    rw [hfeq]
    have hS_le : ‖D.chartInvSqrt x₀‖ ≤ C_S :=
      (D.norm_chartInvSqrt_le hx₀).trans
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (D.neg_rho_le_maxNegRho (subset_closure hx₀)) (by norm_num))
          D.hc₀.le))
    calc ‖(fderiv ℝ g (D.chartMap x₀ y)).comp (D.chartInvSqrt x₀)‖
        ≤ ‖fderiv ℝ g (D.chartMap x₀ y)‖ * ‖D.chartInvSqrt x₀‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_df * C_S := mul_le_mul (hmax_df hcl) hS_le (norm_nonneg _) hMdf
  have hH_g := holderOnWith_closedBall_of_norm_fderiv_le r₀.pos hg_diff (by positivity) hg_df
  refine ⟨hpt, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hx₁ : D.chartMap x₀ y₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₁)
  have hx₂ : D.chartMap x₀ y₂ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₂)
  change edist (@ite _ (D.chartMap x₀ y₁ ∈ D.domain) (Classical.propDecidable _)
      (Real.log (D.F₀ (D.chartMap x₀ y₁))) 0)
    (@ite _ (D.chartMap x₀ y₂ ∈ D.domain) (Classical.propDecidable _)
      (Real.log (D.F₀ (D.chartMap x₀ y₂))) 0) ≤ _
  simp only [hx₁, hx₂, ↓reduceIte, ← hF_eq _ hx₁, ← hF_eq _ hx₂]
  have hle : M_ho.toNNReal ≤ M.toNNReal := Real.toNNReal_le_toNNReal (le_max_right _ _)
  exact (hH_g y₁ hy₁ y₂ hy₂).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))

/-- The background datum `log (D.F₀)` as an element of `WeightedC0Alpha D r₀`. -/
def logF₀Weighted (r₀ : D.ChartRadius) : WeightedC0Alpha D r₀ where
  toFun := fun x ↦ @ite _ (x ∈ D.domain) (Classical.propDecidable _) (Real.log (D.F₀ x)) 0
  zero_outside := fun x hx ↦ by simp [hx]
  bounded := logF₀_weighted_bounded D r₀

@[simp]
lemma logF₀Weighted_apply (r₀ : D.ChartRadius) {x : E} (hx : x ∈ D.domain) :
    logF₀Weighted D r₀ x = Real.log (D.F₀ x) := by
  change @ite _ (x ∈ D.domain) (Classical.propDecidable _) (Real.log (D.F₀ x)) 0 = _
  simp [hx]

lemma det_pulledBackMetricOf_pos {r₀ : D.ChartRadius} {v : WeightedC2Alpha D r₀}
    (hv : IsAdmissibleWeight D r₀ v) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    0 < (pulledBackMetricOf D v x₀ y).det := by
  rw [det_toLinearMap_eq_coordMatrix_det]
  refine ((coordMatrix_posDef_iff _).mpr ⟨isSymmetric_pulledBackMetricOf D v hx₀ hy,
    fun w hw ↦ ?_⟩).det_pos
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hS₀ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hSU : IsUnit (D.chartInvSqrt x₀) :=
    isUnit_of_forall_inner_pos (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
      (D.posDef_blaschkeMetric hx₀))
  have hSw : D.chartInvSqrt x₀ w ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hSU
    have h1 : (u.inv * u.val) w = w := by simp
    change u.inv (u.val w) = w at h1
    rw [hu, h0, map_zero] at h1
    exact hw h1.symm
  have hquad : ⟪pulledBackMetricOf D v x₀ y w, w⟫_ℝ =
      ⟪blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y) (D.chartInvSqrt x₀ w),
        D.chartInvSqrt x₀ w⟫_ℝ := hS₀ _ w
  rw [hquad]
  exact posDef_blaschkeMetricOf_weightedPotential D hv hx _ hSw

private lemma det_fderiv_gradient_weightedPotential_pos {r₀ : D.ChartRadius}
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) {x : E} (hx : x ∈ D.domain) :
    0 < (fderiv ℝ (∇ (weightedPotential D v)) x).det := by
  have hneg : 0 < -weightedPotential D v x := neg_weightedPotential_pos D v hx
  have hfac : fderiv ℝ (∇ (weightedPotential D v)) x =
      (-weightedPotential D v x) • blaschkeMetricOf (weightedPotential D v) x := by
    change fderiv ℝ (∇ (weightedPotential D v)) x =
      (-weightedPotential D v x) • ((-weightedPotential D v x)⁻¹ •
        fderiv ℝ (∇ (weightedPotential D v)) x)
    rw [smul_smul, mul_inv_cancel₀ hneg.ne', one_smul]
  rw [hfac, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  have hdet_g : 0 < (blaschkeMetricOf (weightedPotential D v) x).det := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff _).mpr
      ⟨isSymmetric_blaschkeMetricOf_weightedPotential D v hx,
        posDef_blaschkeMetricOf_weightedPotential D hv hx⟩).det_pos
  exact mul_pos (pow_pos hneg n) hdet_g

private lemma det_pulledBackMetricOf_bounds {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v : WeightedC2Alpha D r₀}
    {lam_g Lam_g : ℝ} (hlam : 0 < lam_g) (hLam : lam_g ≤ Lam_g)
    (heq : ∀ x ∈ D.domain, ∀ w : E,
      lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ∧
      ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ≤
        Lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    (lam_g / 2) ^ n ≤ (pulledBackMetricOf D v x₀ y).det ∧
      (pulledBackMetricOf D v x₀ y).det ≤ (2 * Lam_g) ^ n ∧
      ‖pulledBackMetricOf D v x₀ y‖ ≤ 2 * Lam_g := by
  have hell := (pulledBackMetricOf_elliptic D hr₀ hlam hLam heq hx₀ hy).1
  have hsym := isSymmetric_pulledBackMetricOf D v hx₀ hy
  have hHerm : (coordMatrix (pulledBackMetricOf D v x₀ y)).IsHermitian :=
    (coordMatrix_isHermitian_iff _).mpr hsym
  have hdet_eq : (pulledBackMetricOf D v x₀ y).det = ∏ i : Fin n, hHerm.eigenvalues i := by
    rw [det_toLinearMap_eq_coordMatrix_det, hHerm.det_eq_prod_eigenvalues]
    simp
  have heig : ∀ i : Fin n, lam_g / 2 ≤ hHerm.eigenvalues i ∧
      hHerm.eigenvalues i ≤ 2 * Lam_g := fun i ↦ by
    set vi : E := hHerm.eigenvectorBasis i
    have hnorm : ‖vi‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hquad : ⟪pulledBackMetricOf D v x₀ y vi, vi⟫_ℝ = hHerm.eigenvalues i := by
      have hv_eq := hHerm.mulVec_eigenvectorBasis i
      rw [inner_eq_dotProduct_coordMatrix]
      change dotProduct vi.ofLp ((coordMatrix (pulledBackMetricOf D v x₀ y)).mulVec vi.ofLp) = _
      rw [hv_eq, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct vi.ofLp vi.ofLp = 1 := by
        have h1 : ⟪vi, vi⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      rw [hdot, mul_one]
    have hbd := hell vi
    rw [hnorm, one_pow, mul_one, mul_one, hquad] at hbd
    exact hbd
  have hlo : (lam_g / 2) ^ n ≤ (pulledBackMetricOf D v x₀ y).det := by
    rw [hdet_eq]
    calc (lam_g / 2) ^ n = ∏ _i : Fin n, (lam_g / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, hHerm.eigenvalues i := by
          gcongr with i _
          exact (heig i).1
  have hhi : (pulledBackMetricOf D v x₀ y).det ≤ (2 * Lam_g) ^ n := by
    rw [hdet_eq]
    calc ∏ i : Fin n, hHerm.eigenvalues i
        ≤ ∏ _i : Fin n, (2 * Lam_g) := by
          gcongr with i _
          · exact fun j _ ↦ le_trans (by positivity) (heig j).1
          · exact (heig i).2
      _ = (2 * Lam_g) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnorm : ‖pulledBackMetricOf D v x₀ y‖ ≤ 2 * Lam_g := by
    have hLam_pos : 0 < Lam_g := hlam.trans_le hLam
    refine norm_le_of_isSymmetric_of_inner_le hsym (by positivity) fun w ↦ ?_
    have hw := hell w
    rw [abs_of_nonneg (le_trans (by positivity) hw.1)]
    exact hw.2
  exact ⟨hlo, hhi, hnorm⟩

/-- Exact chart formula for `-log ((-u_v)^{n+2} det (D² u_v))` in any Blaschke chart. -/
lemma neg_log_mongeAmpere_chartMap_eq {r₀ : D.ChartRadius} {v : WeightedC2Alpha D r₀}
    (hv : IsAdmissibleWeight D r₀ v) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    -Real.log ((-weightedPotential D v (D.chartMap x₀ y)) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D v)) (D.chartMap x₀ y)).det) =
      -Real.log (D.F₀ (D.chartMap x₀ y)) -
        (2 * (n : ℝ) + 2) * v (D.chartMap x₀ y) -
        Real.log (pulledBackMetricOf D v x₀ y).det +
        Real.log (D.pulledBackMetric x₀ y).det := by
  set x := D.chartMap x₀ y
  have hx : x ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hu₀_pos : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
  have huv_pos : 0 < -weightedPotential D v x := neg_weightedPotential_pos D v hx
  have hdet_g0 : 0 < (D.blaschkeMetric x).det := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff _).mpr
      ⟨D.isSymmetric_blaschkeMetric hx, D.posDef_blaschkeMetric hx⟩).det_pos
  have hdet_gv : 0 < (blaschkeMetricOf (weightedPotential D v) x).det := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff _).mpr
      ⟨isSymmetric_blaschkeMetricOf_weightedPotential D v hx,
        posDef_blaschkeMetricOf_weightedPotential D hv hx⟩).det_pos
  have hdet_S : (D.chartInvSqrt x₀).det ≠ 0 := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff _).mpr
      ⟨isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀),
        posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
          (D.posDef_blaschkeMetric hx₀)⟩).det_pos.ne'
  have hdet_S2 : 0 < (D.chartInvSqrt x₀).det ^ 2 := sq_pos_of_ne_zero hdet_S
  have hdet_G0 : (D.pulledBackMetric x₀ y).det =
      (D.chartInvSqrt x₀).det ^ 2 * (D.blaschkeMetric x).det := by
    change ((D.chartInvSqrt x₀).toLinearMap.comp
      ((D.blaschkeMetric x).toLinearMap.comp (D.chartInvSqrt x₀).toLinearMap)).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
    simp [ContinuousLinearMap.det, sq]; ring
  have hdet_Gv : (pulledBackMetricOf D v x₀ y).det =
      (D.chartInvSqrt x₀).det ^ 2 * (blaschkeMetricOf (weightedPotential D v) x).det := by
    change ((D.chartInvSqrt x₀).toLinearMap.comp
      ((blaschkeMetricOf (weightedPotential D v) x).toLinearMap.comp
        (D.chartInvSqrt x₀).toLinearMap)).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
    simp [ContinuousLinearMap.det, sq]; ring
  have hF₀_eq : D.F₀ x = (-D.u₀ x) ^ (2 * n + 2) * (D.blaschkeMetric x).det := by
    have hfac : fderiv ℝ (∇ D.u₀) x = (-D.u₀ x) • D.blaschkeMetric x := by
      change fderiv ℝ (∇ D.u₀) x = (-D.u₀ x) • ((-D.u₀ x)⁻¹ • fderiv ℝ (∇ D.u₀) x)
      rw [smul_smul, mul_inv_cancel₀ hu₀_pos.ne', one_smul]
    change (-D.u₀ x) ^ (n + 2) * (fderiv ℝ (∇ D.u₀) x).det = _
    rw [hfac, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin]
    have hpow : (-D.u₀ x) ^ (n + 2) * (-D.u₀ x) ^ n = (-D.u₀ x) ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    calc (-D.u₀ x) ^ (n + 2) * ((-D.u₀ x) ^ n * (D.blaschkeMetric x).det)
        = ((-D.u₀ x) ^ (n + 2) * (-D.u₀ x) ^ n) * (D.blaschkeMetric x).det := by ring
      _ = (-D.u₀ x) ^ (2 * n + 2) * (D.blaschkeMetric x).det := by rw [hpow]
  have hFv_eq : (-weightedPotential D v x) ^ (n + 2) *
      (fderiv ℝ (∇ (weightedPotential D v)) x).det =
      (-weightedPotential D v x) ^ (2 * n + 2) *
        (blaschkeMetricOf (weightedPotential D v) x).det := by
    have hfac : fderiv ℝ (∇ (weightedPotential D v)) x =
        (-weightedPotential D v x) • blaschkeMetricOf (weightedPotential D v) x := by
      change fderiv ℝ (∇ (weightedPotential D v)) x =
        (-weightedPotential D v x) • ((-weightedPotential D v x)⁻¹ •
          fderiv ℝ (∇ (weightedPotential D v)) x)
      rw [smul_smul, mul_inv_cancel₀ huv_pos.ne', one_smul]
    rw [hfac, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin]
    have hpow : (-weightedPotential D v x) ^ (n + 2) * (-weightedPotential D v x) ^ n =
        (-weightedPotential D v x) ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    calc (-weightedPotential D v x) ^ (n + 2) *
          ((-weightedPotential D v x) ^ n * (blaschkeMetricOf (weightedPotential D v) x).det)
        = ((-weightedPotential D v x) ^ (n + 2) * (-weightedPotential D v x) ^ n) *
            (blaschkeMetricOf (weightedPotential D v) x).det := by ring
      _ = (-weightedPotential D v x) ^ (2 * n + 2) *
            (blaschkeMetricOf (weightedPotential D v) x).det := by rw [hpow]
  have hneg_uv : -weightedPotential D v x = (-D.u₀ x) * Real.exp (v x) := by
    change -(D.u₀ x * Real.exp (v x)) = _
    rw [neg_mul]
  rw [hFv_eq, hF₀_eq, hneg_uv, mul_pow, hdet_G0, hdet_Gv]
  have hF₀_pos : 0 < (-D.u₀ x) ^ (2 * n + 2) * (D.blaschkeMetric x).det :=
    mul_pos (pow_pos hu₀_pos _) hdet_g0
  rw [Real.log_mul (mul_pos (pow_pos hu₀_pos _) (pow_pos (Real.exp_pos _) _)).ne' hdet_gv.ne',
    Real.log_mul (pow_pos hu₀_pos _).ne' (pow_pos (Real.exp_pos _) _).ne',
    Real.log_mul (pow_pos hu₀_pos _).ne' hdet_g0.ne',
    Real.log_mul hdet_S2.ne' hdet_gv.ne',
    Real.log_mul hdet_S2.ne' hdet_g0.ne']
  simp only [Real.log_pow, Real.log_exp]
  push_cast
  ring

/-- Uniform Hölder bound on `pulledBackMetricOf D v x₀` on `closedBall 0 r₀.val` depending only on
`‖v‖` (and `D, hr₀`). -/
lemma holderOnWith_pulledBackMetricOf {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (v : WeightedC2Alpha D r₀) :
    ∃ K_G : ℝ, 0 ≤ K_G ∧ ∀ x₀ ∈ D.domain,
      HolderOnWith K_G.toNNReal weightedAlpha (pulledBackMetricOf D v x₀)
        (closedBall (0 : E) r₀.val) := by
  obtain ⟨M_G0, hM_G0⟩ := hr₀.metric_C2
  set M_G := max M_G0 0
  set M_v := ‖v‖
  have hMG : 0 ≤ M_G := le_max_right _ _
  have hMv : 0 ≤ M_v := norm_nonneg v
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  have hdr : 0 ≤ d_r := Real.rpow_nonneg (by linarith [r₀.pos]) _
  set K_H0 : ℝ := 4 * d_r
  set K_gV : ℝ := M_v * d_r
  set K_G : ℝ := M_G * d_r + 2 * (K_H0 * M_v + Real.sqrt 2 * K_gV) + 2 * M_v * K_gV + M_v
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  let R1 : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  have hR1_norm : ‖R1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    change ‖⟪u, z⟫_ℝ • w‖ ≤ 1 * ‖u‖ * ‖w‖ * ‖z‖
    rw [norm_smul, Real.norm_eq_abs, one_mul]
    calc |⟪u, z⟫_ℝ| * ‖w‖ ≤ (‖u‖ * ‖z‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u z) (norm_nonneg w)
      _ = ‖u‖ * ‖w‖ * ‖z‖ := by ring
  refine ⟨K_G, by positivity, fun x₀ hx₀ ↦ ?_⟩
  have hG0_diff : ∀ y ∈ closedBall (0 : E) r₀.val, DifferentiableAt ℝ (D.pulledBackMetric x₀) y :=
    fun y hy ↦ by
      have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
      have hu : ContDiffAt ℝ 3 D.u₀ (D.chartMap x₀ y) :=
        (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx)).of_le (by simp)
      have hinv : DifferentiableAt ℝ (fun z ↦ (-D.u₀ z)⁻¹) (D.chartMap x₀ y) :=
        ((hasDerivAt_inv (D.neg_u₀_pos_of_mem hx).ne').comp_hasFDerivAt (D.chartMap x₀ y)
          (hu.differentiableAt (by norm_num)).hasFDerivAt.neg).differentiableAt
      have hgrad : ContDiffAt ℝ 2 (∇ D.u₀) (D.chartMap x₀ y) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
          (hu.fderiv_right (m := 2) (by norm_num))
      have hhess : DifferentiableAt ℝ (fderiv ℝ (∇ D.u₀)) (D.chartMap x₀ y) :=
        (hgrad.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hg : DifferentiableAt ℝ D.blaschkeMetric (D.chartMap x₀ y) := hinv.smul hhess
      let hS := D.chartInvSqrt x₀
      have hconj : DifferentiableAt ℝ (fun z ↦ hS ∘L D.blaschkeMetric z ∘L hS)
          (D.chartMap x₀ y) :=
        ((ContinuousLinearMap.compL ℝ E E E hS).hasFDerivAt.comp _
          (((ContinuousLinearMap.compL ℝ E E E).flip hS).hasFDerivAt.comp _
            hg.hasFDerivAt)).differentiableAt
      exact hconj.comp y ((D.contDiff_chartMap x₀).contDiffAt.differentiableAt (by simp))
  have hG0_H : HolderOnWith (M_G * d_r).toNNReal weightedAlpha (D.pulledBackMetric x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos hG0_diff hMG
      (fun y hy ↦ (hM_G0 x₀ hx₀ y (hsub hy)).2.1.trans (le_max_left _ _))
  have hH0_diff : ∀ y ∈ closedBall (0 : E) r₀.val, DifferentiableAt ℝ (chartLogGrad₀ D x₀) y :=
    fun y hy ↦ by
      have hyU : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
      have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log (-D.u₀ (D.chartMap x₀ z))) y := by
        have hu : ContDiffAt ℝ 2 (fun z ↦ -D.u₀ (D.chartMap x₀ z)) y :=
          (((D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hyU)).of_le (by simp)).comp y
            ((D.contDiff_chartMap x₀).contDiffAt.of_le (by simp))).neg
        exact hu.log (D.neg_u₀_pos_of_mem hyU).ne'
      exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
        (hlog.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hH0_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖chartLogGrad₀ D x₀ y‖ ≤ Real.sqrt 2 :=
    fun y hy ↦ norm_chartLogGrad₀_le D hr₀ hx₀ (hsub hy)
  have hH0_H : HolderOnWith K_H0.toNNReal weightedAlpha (chartLogGrad₀ D x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos hH0_diff (by norm_num)
      (fun y hy ↦ norm_fderiv_chartLogGrad₀_le D hr₀ hx₀ (hsub hy))
  have hv_b := v.chart_bounds_le_norm hx₀
  have hgV_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖∇ (v ∘ D.chartMap x₀) y‖ ≤ M_v := fun y hy ↦ by
    simpa [gradient, LinearIsometryEquiv.norm_map] using hv_b.2.1 y hy
  have hgV_diff : ∀ y ∈ closedBall (0 : E) r₀.val,
      DifferentiableAt ℝ (∇ (v ∘ D.chartMap x₀)) y := fun y hy ↦
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
      ((v.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1) (by norm_num))).differentiableAt
        (by norm_num)
  have hgV_H : HolderOnWith K_gV.toNNReal weightedAlpha (∇ (v ∘ D.chartMap x₀))
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos hgV_diff hMv fun y hy ↦ by
      rw [← norm_fderiv_fderiv_eq_norm_fderiv_gradient (v.contDiffAt_chart hx₀ (hsub hy))]
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z₁ ↦ ?_).trans
        (hv_b.2.2.1 y hy)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ ↦ ?_
      have hev : fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y z₁ z₂ =
          iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y ![z₁, z₂] := by
        simp [iteratedFDeriv_two_apply]
      rw [hev]
      calc ‖iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y ![z₁, z₂]‖
          ≤ ‖iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y‖ * ∏ i : Fin 2, ‖![z₁, z₂] i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y‖ * ‖z₁‖ * ‖z₂‖ := by
            simp [Fin.prod_univ_two, mul_assoc]
  have hD2V_H : HolderOnWith M_v.toNNReal weightedAlpha (fderiv ℝ (∇ (v ∘ D.chartMap x₀)))
      (closedBall (0 : E) r₀.val) := by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ hMv, dist_eq_norm]
    have hc : ∀ y ∈ closedBall (0 : E) r₀.val, fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y =
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y) := fun y hy ↦
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y
        (((v.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have h1 : ‖fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y₁ - fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y₂‖ ≤
        ‖fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y₁ -
          fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y₂‖ := by
      rw [hc y₁ hy₁, hc y₂ hy₂, ← ContinuousLinearMap.comp_sub]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      change ‖(InnerProductSpace.toDual ℝ E).symm _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.le_opNorm _ z
    have h2 : ‖fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y₁ -
        fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y₂‖ ≤
        ‖iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₁ -
          iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₂‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ ↦ ?_
      have hev : (fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y₁ -
          fderiv ℝ (fderiv ℝ (v ∘ D.chartMap x₀)) y₂) z₁ z₂ =
          (iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₁ -
            iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₂) ![z₁, z₂] := by
        simp [iteratedFDeriv_two_apply]
      rw [hev]
      calc ‖(iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₁ -
              iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₂) ![z₁, z₂]‖
          ≤ ‖iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₁ -
              iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₂‖ * ∏ i : Fin 2, ‖![z₁, z₂] i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₁ -
              iteratedFDeriv ℝ 2 (v ∘ D.chartMap x₀) y₂‖ * ‖z₁‖ * ‖z₂‖ := by
            simp [Fin.prod_univ_two, mul_assoc]
    have h3 := hv_b.2.2.2.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ hMv, dist_eq_norm] at h3
    exact (h1.trans h2).trans h3
  have hH_t1 := holderOnWith_bilinear_apply R1 (Real.sqrt_nonneg 2) hMv (by positivity)
    (by positivity) hH0_M hgV_M hH0_H hgV_H
  have hH_t2 := holderOnWith_bilinear_apply R1 hMv (Real.sqrt_nonneg 2) (by positivity)
    (by positivity) hgV_M hH0_M hgV_H hH0_H
  have hH_t3 := holderOnWith_bilinear_apply R1 hMv hMv (by positivity) (by positivity)
    hgV_M hgV_M hgV_H hgV_H
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hsplit : ∀ y ∈ closedBall (0 : E) r₀.val, pulledBackMetricOf D v x₀ y =
      D.pulledBackMetric x₀ y - R1 (chartLogGrad₀ D x₀ y) (∇ (v ∘ D.chartMap x₀) y) -
      R1 (∇ (v ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y) -
      R1 (∇ (v ∘ D.chartMap x₀) y) (∇ (v ∘ D.chartMap x₀) y) -
      fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y := fun y hy ↦ by
    apply ContinuousLinearMap.ext; intro w
    simpa [R1] using pulledBackMetricOf_apply D v hx₀ (hsub hy) w
  rw [hsplit y₁ hy₁, hsplit y₂ hy₂]
  have h0 := hG0_H.dist_le hy₁ hy₂
  have h1 := hH_t1.dist_le hy₁ hy₂
  have h2 := hH_t2.dist_le hy₁ hy₂
  have h3 := hH_t3.dist_le hy₁ hy₂
  have h4 := hD2V_H.dist_le hy₁ hy₂
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at h0 h1 h2 h3 h4
  have hsub5 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : E →L[ℝ] E,
      ‖(a₁ - b₁ - c₁ - d₁ - e₁) - (a₂ - b₂ - c₂ - d₂ - e₂)‖ ≤
        ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ :=
    fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ ↦ by
      have heq' : (a₁ - b₁ - c₁ - d₁ - e₁) - (a₂ - b₂ - c₂ - d₂ - e₂) =
          (a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂) - (d₁ - d₂) - (e₁ - e₂) := by abel
      rw [heq']
      linarith [norm_sub_le ((a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂) - (d₁ - d₂)) (e₁ - e₂),
        norm_sub_le ((a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂)) (d₁ - d₂),
        norm_sub_le ((a₁ - a₂) - (b₁ - b₂)) (c₁ - c₂),
        norm_sub_le (a₁ - a₂) (b₁ - b₂)]
  have hsum := (hsub5 _ _ _ _ _ _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4)
  have hR1_le : ∀ x : ℝ, 0 ≤ x → ‖R1‖ * x ≤ x := fun x hx ↦ by
    simpa using mul_le_mul_of_nonneg_right hR1_norm hx
  have hrp : 0 ≤ dist y₁ y₂ ^ (weightedAlpha : ℝ) := by positivity
  have h1' := hR1_le (K_H0 * M_v + Real.sqrt 2 * K_gV) (by positivity)
  have h2' := hR1_le (K_gV * Real.sqrt 2 + M_v * K_H0) (by positivity)
  have h3' := hR1_le (K_gV * M_v + M_v * K_gV) (by positivity)
  have hcoef : M_G * d_r + ‖R1‖ * (K_H0 * M_v + Real.sqrt 2 * K_gV) +
      ‖R1‖ * (K_gV * Real.sqrt 2 + M_v * K_H0) +
      ‖R1‖ * (K_gV * M_v + M_v * K_gV) + M_v ≤ K_G := by
    dsimp only [K_G]; linarith
  calc _ ≤ (M_G * d_r + ‖R1‖ * (K_H0 * M_v + Real.sqrt 2 * K_gV) +
          ‖R1‖ * (K_gV * Real.sqrt 2 + M_v * K_H0) +
          ‖R1‖ * (K_gV * M_v + M_v * K_gV) + M_v) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by linarith
    _ ≤ K_G * dist y₁ y₂ ^ (weightedAlpha : ℝ) := mul_le_mul_of_nonneg_right hcoef hrp

lemma mongeAmpere_admissible_weightedC0Alpha {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v : WeightedC2Alpha D r₀}
    (hv : IsAdmissibleWeight D r₀ v) :
    ∃ M : ℝ, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val,
        |@ite _ (D.chartMap x₀ y ∈ D.domain) (Classical.propDecidable _)
          (-Real.log ((-weightedPotential D v (D.chartMap x₀ y)) ^ (n + 2) *
            (fderiv ℝ (∇ (weightedPotential D v)) (D.chartMap x₀ y)).det)) 0| ≤ M) ∧
      HolderOnWith M.toNNReal weightedAlpha
        ((fun x ↦ @ite _ (x ∈ D.domain) (Classical.propDecidable _)
          (-Real.log ((-weightedPotential D v x) ^ (n + 2) *
            (fderiv ℝ (∇ (weightedPotential D v)) x).det)) 0) ∘ D.chartMap x₀)
        (closedBall (0 : E) r₀.val) := by
  obtain ⟨lam_g, Lam_g, hlam, hLam, heq⟩ := hv.equiv
  obtain ⟨K_Gv, hKGv, hHv⟩ := holderOnWith_pulledBackMetricOf D hr₀ v
  obtain ⟨K_G0, hKG0, hH0⟩ := holderOnWith_pulledBackMetricOf D hr₀ (0 : WeightedC2Alpha D r₀)
  have hLam_pos : 0 < Lam_g := hlam.trans_le hLam
  obtain ⟨L_v, hLv, hLip_v⟩ := exists_det_lipschitz_on_closedBall n (R := 2 * Lam_g) (by positivity)
  obtain ⟨L_0, hL0, hLip_0⟩ := exists_det_lipschitz_on_closedBall n (R := 2) (by norm_num)
  obtain ⟨M_F, hM_F⟩ := (logF₀Weighted D r₀).bounded
  set M_F' := max M_F 0
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  set c_v : ℝ := (lam_g / 2) ^ n
  set C_v : ℝ := (2 * Lam_g) ^ n
  set c_0 : ℝ := (1 / 2 : ℝ) ^ n
  set C_0 : ℝ := (2 : ℝ) ^ n
  have hcv : 0 < c_v := pow_pos (half_pos hlam) n
  have hc0 : 0 < c_0 := pow_pos (by norm_num) n
  set M_logv : ℝ := max |Real.log c_v| |Real.log C_v|
  set M_log0 : ℝ := max |Real.log c_0| |Real.log C_0|
  set M_pt : ℝ := M_F' + (2 * (n : ℝ) + 2) * ‖v‖ + M_logv + M_log0
  set K_ho : ℝ := M_F' + (2 * (n : ℝ) + 2) * ‖v‖ * d_r + c_v⁻¹ * L_v * K_Gv + c_0⁻¹ * L_0 * K_G0
  set M : ℝ := max M_pt K_ho
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hlog_lip : ∀ {a x₁ x₂ : ℝ}, 0 < a → a ≤ x₁ → a ≤ x₂ →
      |Real.log x₁ - Real.log x₂| ≤ a⁻¹ * |x₁ - x₂| := fun {a x₁ x₂} ha hx₁ hx₂ ↦ by
    have hdiff : ∀ t ∈ Ici a, DifferentiableAt ℝ Real.log t := fun t ht ↦
      Real.differentiableAt_log (lt_of_lt_of_le ha ht).ne'
    have hder : ∀ t ∈ Ici a, ‖deriv Real.log t‖ ≤ a⁻¹ := fun t ht ↦ by
      rw [Real.deriv_log, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (ha.le.trans ht))]
      exact inv_anti₀ ha ht
    have hmv := (convex_Ici a).norm_image_sub_le_of_norm_deriv_le hdiff hder hx₂ hx₁
    simpa [Real.norm_eq_abs] using hmv
  have hG0_eq : ∀ x₀ y, pulledBackMetricOf D (0 : WeightedC2Alpha D r₀) x₀ y =
      D.pulledBackMetric x₀ y := fun x₀ y ↦ by
    have heq0 : weightedPotential D (0 : WeightedC2Alpha D r₀) = D.u₀ :=
      funext (weightedPotential_zero D)
    change D.chartInvSqrt x₀ ∘L blaschkeMetricOf (weightedPotential D 0) (D.chartMap x₀ y) ∘L
        D.chartInvSqrt x₀ =
      D.chartInvSqrt x₀ ∘L D.blaschkeMetric (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀
    rw [heq0, blaschkeMetricOf_u₀]
  have h0_equiv : ∀ x ∈ D.domain, ∀ w : E,
      1 * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪blaschkeMetricOf (weightedPotential D (0 : WeightedC2Alpha D r₀)) x w, w⟫_ℝ ∧
      ⟪blaschkeMetricOf (weightedPotential D (0 : WeightedC2Alpha D r₀)) x w, w⟫_ℝ ≤
        1 * ⟪D.blaschkeMetric x w, w⟫_ℝ := fun x _ w ↦ by
    have heq0 : weightedPotential D (0 : WeightedC2Alpha D r₀) = D.u₀ :=
      funext (weightedPotential_zero D)
    rw [heq0, blaschkeMetricOf_u₀, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  refine ⟨M, fun x₀ hx₀ ↦ ?_⟩
  have hdet_v_bnd : ∀ y ∈ closedBall (0 : E) r₀.val,
      c_v ≤ (pulledBackMetricOf D v x₀ y).det ∧
      (pulledBackMetricOf D v x₀ y).det ≤ C_v ∧
      ‖pulledBackMetricOf D v x₀ y‖ ≤ 2 * Lam_g := fun y hy ↦
    det_pulledBackMetricOf_bounds D hr₀ hlam hLam heq hx₀ (hsub hy)
  have hdet_0_bnd : ∀ y ∈ closedBall (0 : E) r₀.val,
      c_0 ≤ (D.pulledBackMetric x₀ y).det ∧
      (D.pulledBackMetric x₀ y).det ≤ C_0 ∧
      ‖D.pulledBackMetric x₀ y‖ ≤ 2 := fun y hy ↦ by
    have h := det_pulledBackMetricOf_bounds D hr₀ zero_lt_one le_rfl h0_equiv hx₀ (hsub hy)
    simpa [hG0_eq, c_0, C_0] using h
  have hv_b := v.chart_bounds_le_norm hx₀
  have hpt : ∀ y ∈ closedBall (0 : E) r₀.val,
      |@ite _ (D.chartMap x₀ y ∈ D.domain) (Classical.propDecidable _)
        (-Real.log ((-weightedPotential D v (D.chartMap x₀ y)) ^ (n + 2) *
          (fderiv ℝ (∇ (weightedPotential D v)) (D.chartMap x₀ y)).det)) 0| ≤ M := fun y hy ↦ by
    have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    simp only [hx, ↓reduceIte]
    rw [neg_log_mongeAmpere_chartMap_eq D hv hx₀ (hsub hy)]
    have hF1 : |Real.log (D.F₀ (D.chartMap x₀ y))| ≤ M_F' := by
      have h := (hM_F x₀ hx₀).1 y hy
      rw [logF₀Weighted_apply D r₀ hx] at h
      exact h.trans (le_max_left _ _)
    have hv1 : |v (D.chartMap x₀ y)| ≤ ‖v‖ := hv_b.1 y hy
    have hlv : |Real.log (pulledBackMetricOf D v x₀ y).det| ≤ M_logv := by
      have hb := hdet_v_bnd y hy
      rw [abs_le]
      constructor
      · linarith [Real.log_le_log hcv hb.1, neg_abs_le (Real.log c_v),
          le_max_left |Real.log c_v| |Real.log C_v|]
      · linarith [Real.log_le_log (lt_of_lt_of_le hcv hb.1) hb.2.1, le_abs_self (Real.log C_v),
          le_max_right |Real.log c_v| |Real.log C_v|]
    have hl0 : |Real.log (D.pulledBackMetric x₀ y).det| ≤ M_log0 := by
      have hb := hdet_0_bnd y hy
      rw [abs_le]
      constructor
      · linarith [Real.log_le_log hc0 hb.1, neg_abs_le (Real.log c_0),
          le_max_left |Real.log c_0| |Real.log C_0|]
      · linarith [Real.log_le_log (lt_of_lt_of_le hc0 hb.1) hb.2.1, le_abs_self (Real.log C_0),
          le_max_right |Real.log c_0| |Real.log C_0|]
    have htri : |-Real.log (D.F₀ (D.chartMap x₀ y)) - (2 * (n : ℝ) + 2) * v (D.chartMap x₀ y) -
        Real.log (pulledBackMetricOf D v x₀ y).det + Real.log (D.pulledBackMetric x₀ y).det| ≤
        |Real.log (D.F₀ (D.chartMap x₀ y))| + (2 * (n : ℝ) + 2) * |v (D.chartMap x₀ y)| +
        |Real.log (pulledBackMetricOf D v x₀ y).det| + |Real.log (D.pulledBackMetric x₀ y).det| :=
          by
      have hpos_c : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
      calc _ ≤ |-Real.log (D.F₀ (D.chartMap x₀ y)) - (2 * (n : ℝ) + 2) * v (D.chartMap x₀ y) -
              Real.log (pulledBackMetricOf D v x₀ y).det| +
              |Real.log (D.pulledBackMetric x₀ y).det| := abs_add_le _ _
        _ ≤ |-Real.log (D.F₀ (D.chartMap x₀ y)) - (2 * (n : ℝ) + 2) * v (D.chartMap x₀ y)| +
              |Real.log (pulledBackMetricOf D v x₀ y).det| +
              |Real.log (D.pulledBackMetric x₀ y).det| := by
            linarith [abs_sub (-Real.log (D.F₀ (D.chartMap x₀ y)) -
              (2 * (n : ℝ) + 2) * v (D.chartMap x₀ y)) (Real.log (pulledBackMetricOf D v x₀ y).det)]
        _ ≤ |-Real.log (D.F₀ (D.chartMap x₀ y))| + |(2 * (n : ℝ) + 2) * v (D.chartMap x₀ y)| +
              |Real.log (pulledBackMetricOf D v x₀ y).det| +
              |Real.log (D.pulledBackMetric x₀ y).det| := by
            linarith [abs_sub (-Real.log (D.F₀ (D.chartMap x₀ y)))
              ((2 * (n : ℝ) + 2) * v (D.chartMap x₀ y))]
        _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg hpos_c]
    have hmul : (2 * (n : ℝ) + 2) * |v (D.chartMap x₀ y)| ≤ (2 * (n : ℝ) + 2) * ‖v‖ :=
      mul_le_mul_of_nonneg_left hv1 (by positivity)
    exact (htri.trans (by dsimp only [M_pt]; linarith)).trans (le_max_left _ _)
  have hv_H : HolderOnWith (‖v‖ * d_r).toNNReal weightedAlpha (v ∘ D.chartMap x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
      (fun y hy ↦ (v.contDiffAt_chart hx₀ (hsub hy)).differentiableAt (by norm_num))
      (norm_nonneg v) hv_b.2.1
  refine ⟨hpt, ?_⟩
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  have hx₁ : D.chartMap x₀ y₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₁)
  have hx₂ : D.chartMap x₀ y₂ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₂)
  change dist (@ite _ (D.chartMap x₀ y₁ ∈ D.domain) (Classical.propDecidable _) _ 0)
    (@ite _ (D.chartMap x₀ y₂ ∈ D.domain) (Classical.propDecidable _) _ 0) ≤ _
  simp only [hx₁, hx₂, ↓reduceIte]
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ M_F' := le_max_right _ _
    have h2 : 0 ≤ M_logv := le_trans (abs_nonneg _) (le_max_left _ _)
    have h3 : 0 ≤ M_log0 := le_trans (abs_nonneg _) (le_max_left _ _)
    have h4 : 0 ≤ M_pt := by dsimp only [M_pt]; positivity
    exact h4.trans (le_max_left _ _)
  rw [Real.coe_toNNReal M hM_nn, Real.dist_eq, neg_log_mongeAmpere_chartMap_eq D hv hx₀ (hsub hy₁),
    neg_log_mongeAmpere_chartMap_eq D hv hx₀ (hsub hy₂)]
  have hF_d := (hM_F x₀ hx₀).2.dist_le hy₁ hy₂
  simp only [Function.comp_apply] at hF_d
  rw [Real.dist_eq, logF₀Weighted_apply D r₀ hx₁, logF₀Weighted_apply D r₀ hx₂] at hF_d
  have hMF_coe : (M_F.toNNReal : ℝ) ≤ M_F' := by
    by_cases h : 0 ≤ M_F
    · rw [Real.coe_toNNReal M_F h]; exact le_max_left _ _
    · rw [Real.toNNReal_of_nonpos (le_of_not_ge h), NNReal.coe_zero]; exact le_max_right _ _
  have hF_le : |Real.log (D.F₀ (D.chartMap x₀ y₁)) - Real.log (D.F₀ (D.chartMap x₀ y₂))| ≤
      M_F' * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
    hF_d.trans (mul_le_mul_of_nonneg_right hMF_coe (by positivity))
  have hv_d := hv_H.dist_le hy₁ hy₂
  simp only [Function.comp_apply] at hv_d
  have hdr_nn : 0 ≤ d_r := Real.rpow_nonneg (by linarith [r₀.pos]) _
  rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (norm_nonneg v) hdr_nn)] at hv_d
  have hGv_d := (hHv x₀ hx₀).dist_le hy₁ hy₂
  rw [dist_eq_norm, Real.coe_toNNReal _ hKGv] at hGv_d
  have hG0_d := (hH0 x₀ hx₀).dist_le hy₁ hy₂
  rw [dist_eq_norm, Real.coe_toNNReal _ hKG0, hG0_eq, hG0_eq] at hG0_d
  have hlv_d : |Real.log (pulledBackMetricOf D v x₀ y₁).det -
      Real.log (pulledBackMetricOf D v x₀ y₂).det| ≤
      c_v⁻¹ * L_v * K_Gv * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
    have h1 := hlog_lip hcv (hdet_v_bnd y₁ hy₁).1 (hdet_v_bnd y₂ hy₂).1
    have h2 := hLip_v _ _ (hdet_v_bnd y₁ hy₁).2.2 (hdet_v_bnd y₂ hy₂).2.2
    calc _ ≤ c_v⁻¹ * (L_v * ‖pulledBackMetricOf D v x₀ y₁ - pulledBackMetricOf D v x₀ y₂‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcv.le))
      _ ≤ c_v⁻¹ * (L_v * (K_Gv * dist y₁ y₂ ^ (weightedAlpha : ℝ))) := by gcongr
      _ = _ := by ring
  have hl0_d : |Real.log (D.pulledBackMetric x₀ y₁).det -
      Real.log (D.pulledBackMetric x₀ y₂).det| ≤
      c_0⁻¹ * L_0 * K_G0 * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
    have h1 := hlog_lip hc0 (hdet_0_bnd y₁ hy₁).1 (hdet_0_bnd y₂ hy₂).1
    have h2 := hLip_0 _ _ (hdet_0_bnd y₁ hy₁).2.2 (hdet_0_bnd y₂ hy₂).2.2
    calc _ ≤ c_0⁻¹ * (L_0 * ‖D.pulledBackMetric x₀ y₁ - D.pulledBackMetric x₀ y₂‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc0.le))
      _ ≤ c_0⁻¹ * (L_0 * (K_G0 * dist y₁ y₂ ^ (weightedAlpha : ℝ))) := by gcongr
      _ = _ := by ring
  have hcomb : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
      |(-a₁ - b₁ - c₁ + d₁) - (-a₂ - b₂ - c₂ + d₂)| ≤
        |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ↦ by
    have heq' : (-a₁ - b₁ - c₁ + d₁) - (-a₂ - b₂ - c₂ + d₂) =
        -(a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂) + (d₁ - d₂) := by ring
    rw [heq']
    linarith [abs_add_le (-(a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂)) (d₁ - d₂),
      abs_sub (-(a₁ - a₂) - (b₁ - b₂)) (c₁ - c₂),
      abs_sub (-(a₁ - a₂)) (b₁ - b₂), abs_neg (a₁ - a₂)]
  have h1 := hcomb (Real.log (D.F₀ (D.chartMap x₀ y₁))) (Real.log (D.F₀ (D.chartMap x₀ y₂)))
    ((2 * (n : ℝ) + 2) * v (D.chartMap x₀ y₁)) ((2 * (n : ℝ) + 2) * v (D.chartMap x₀ y₂))
    (Real.log (pulledBackMetricOf D v x₀ y₁).det) (Real.log (pulledBackMetricOf D v x₀ y₂).det)
    (Real.log (D.pulledBackMetric x₀ y₁).det) (Real.log (D.pulledBackMetric x₀ y₂).det)
  have h2 : |(2 * (n : ℝ) + 2) * v (D.chartMap x₀ y₁) -
      (2 * (n : ℝ) + 2) * v (D.chartMap x₀ y₂)| ≤
      (2 * (n : ℝ) + 2) * (‖v‖ * d_r) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)]
    calc (2 * (n : ℝ) + 2) * |v (D.chartMap x₀ y₁) - v (D.chartMap x₀ y₂)|
        ≤ (2 * (n : ℝ) + 2) * (‖v‖ * d_r * dist y₁ y₂ ^ (weightedAlpha : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_d (by positivity)
      _ = _ := by ring
  have hK_le : K_ho ≤ M := le_max_right _ _
  calc _ ≤ K_ho * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
        dsimp only [K_ho]; linarith
    _ ≤ M * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)

/-- The nonlinear Cheng–Yau Monge–Ampère operator `v ↦ -log ((-u_v)^{n+2} det (D² u_v))`
from `WeightedC2Alpha D r₀` to `WeightedC0Alpha D r₀` (extended by `0` outside the open set of
admissible weights). -/
def mongeAmpereMap {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) : WeightedC0Alpha D r₀ :=
  @dite _ (IsAdmissibleWeight D r₀ v) (Classical.propDecidable _)
    (fun hv ↦
      { toFun := fun x ↦ @ite _ (x ∈ D.domain) (Classical.propDecidable _)
          (-Real.log ((-weightedPotential D v x) ^ (n + 2) *
            (fderiv ℝ (∇ (weightedPotential D v)) x).det)) 0
        zero_outside := fun x hx ↦ by simp [hx]
        bounded := mongeAmpere_admissible_weightedC0Alpha D hr₀ hv })
    (fun _ ↦ 0)

@[simp]
lemma mongeAmpereMap_apply {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) {x : E} (hx : x ∈ D.domain) :
    mongeAmpereMap D hr₀ v x =
      -Real.log ((-weightedPotential D v x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D v)) x).det) := by
  simp only [mongeAmpereMap, hv, ↓reduceDIte]
  simp [hx]

lemma mongeAmpereMap_zero {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) :
    mongeAmpereMap D hr₀ 0 = -logF₀Weighted D r₀ := by
  apply WeightedC0Alpha.ext_on_domain
  intro x hx
  rw [mongeAmpereMap_apply D hr₀ (isAdmissibleWeight_zero D r₀) hx]
  have hneg : (-logF₀Weighted D r₀) x = -(logF₀Weighted D r₀ x) := rfl
  rw [hneg, logF₀Weighted_apply D r₀ hx]
  have heq0 : weightedPotential D (0 : WeightedC2Alpha D r₀) = D.u₀ :=
    funext (weightedPotential_zero D)
  rw [heq0]
  rfl

lemma mongeAmpereMap_eq_iff {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) {t : ℝ} :
    mongeAmpereMap D hr₀ v = -(1 - t) • logF₀Weighted D r₀ ↔
      ∀ x ∈ D.domain, (-weightedPotential D v x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D v)) x).det = (D.F₀ x) ^ (1 - t) := by
  obtain ⟨_, F_ext, c_F, _, _, _, _, hc_F, hF_eq, hF_bnd⟩ := D.exists_F₀_smooth_and_bounds
  have hF_pos : ∀ x ∈ D.domain, 0 < D.F₀ x := fun x hx ↦ by
    rw [← hF_eq x hx]
    exact lt_of_lt_of_le hc_F (hF_bnd x (subset_closure hx)).1
  constructor
  · intro h x hx
    have hval := congrArg (fun f : WeightedC0Alpha D r₀ ↦ f x) h
    have hrhs : (-(1 - t) • logF₀Weighted D r₀) x = -(1 - t) * Real.log (D.F₀ x) := by
      change -(1 - t) * logF₀Weighted D r₀ x = _
      rw [logF₀Weighted_apply D r₀ hx]
    rw [mongeAmpereMap_apply D hr₀ hv hx, hrhs] at hval
    have hlog : Real.log ((-weightedPotential D v x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D v)) x).det) =
        Real.log ((D.F₀ x) ^ (1 - t)) := by
      rw [Real.log_rpow (hF_pos x hx)]
      linarith
    have hpos_lhs : 0 < (-weightedPotential D v x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D v)) x).det :=
      mul_pos (pow_pos (neg_weightedPotential_pos D v hx) _)
        (det_fderiv_gradient_weightedPotential_pos D hv hx)
    exact Real.log_injOn_pos hpos_lhs (Real.rpow_pos_of_pos (hF_pos x hx) _) hlog
  · intro hpde
    apply WeightedC0Alpha.ext_on_domain
    intro x hx
    rw [mongeAmpereMap_apply D hr₀ hv hx, hpde x hx, Real.log_rpow (hF_pos x hx)]
    change -((1 - t) * Real.log (D.F₀ x)) = -(1 - t) * logF₀Weighted D r₀ x
    rw [logF₀Weighted_apply D r₀ hx]
    ring

end MongeAmpereOperator

end TauCeti
