module

public import PaperLib.Geometry.Convex.MixedVolume.KubotaFormula

import PaperLib.Geometry.Convex.SmoothBody
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# The Goodey–Weil Mean Section Body and Lutwak-Type Identities

This module defines and develops the Goodey–Weil mean section body $\overline{\mathrm{M}}_j K$ on
`ConvexBody (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`, `1 ≤ j ≤ n - 1`) together with its structural
properties (`meanSectionBody_one_eq_add_neg`, `meanSectionBody_unitBall`, `meanSectionBody_vadd`,
`meanSectionBody_smul`, `meanSectionBody_mono`, `meanSectionBody_neg`, `neg_meanSectionBody`,
`meanSectionBody_isOriginSymmetric`, `meanSectionBody_map_linearIsometryEquiv`,
`continuous_meanSectionBody`, `interior_meanSectionBody_nonempty`), mean-width identity
$W_{n - 1}(\overline{\mathrm{M}}_j K) = \kappa_j W_{n - j}(K)$, Lutwak-type representation
$W_{n - i}(K, \overline{\mathrm{M}}_j L) = \frac{\kappa_{j - 1}}{j \kappa_{n - 1}}
\int_{S^{n-1}} V(L[j], D_u[n - j])\, dS_{i - 1}(K, u)$, and concrete $\mathbb{R}^3$ witnesses.

## Main declarations

- `ConvexBody.meanSectionSupportFun`, `ConvexBody.meanSectionBody`,
  `ConvexBody.meanSectionBody_def`, `ConvexBody.innerSupportFun_meanSectionBody_eq_radon`,
  `ConvexBody.innerSupportFun_meanSectionBody_eq_const_mul_mixedVolume`.
- `ConvexBody.meanSectionBody_one_eq_add_neg`, `ConvexBody.meanSectionBody_unitBall`,
  `ConvexBody.meanSectionBody_vadd`, `ConvexBody.meanSectionBody_smul`,
  `ConvexBody.meanSectionBody_mono`, `ConvexBody.meanSectionBody_neg`,
  `ConvexBody.neg_meanSectionBody`, `ConvexBody.meanSectionBody_isOriginSymmetric`,
  `ConvexBody.meanSectionBody_map_linearIsometryEquiv`, `ConvexBody.continuous_meanSectionBody`,
  `ConvexBody.interior_meanSectionBody_nonempty`.
- `ConvexBody.quermassintegralMixed_pred_meanSectionBody`,
  `ConvexBody.mixedQuermassintegral_meanSectionBody_eq_integral`,
  `ConvexBody.meanSectionBody_two_unitBall_three`,
  `ConvexBody.quermassintegralMixed_two_meanSectionBody_two_unitBall_three`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Support Function of the Goodey–Weil Mean Section Body -/

section MeanSectionSupportFun

private def unitDir {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne'])⟩

private lemma unitDir_smul_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖x‖ • (unitDir hx).1 = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul]

private lemma unitDir_smul_of_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) : unitDir (smul_ne_zero hc.ne' hx) = unitDir hx := by
  apply Subtype.ext
  change ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

/-- Auxiliary support-function candidate for `ConvexBody.meanSectionBody`:
for `2 ≤ n` and `1 ≤ j ≤ n - 1`, `‖x‖ * (R_{j,1} vol_j(K | ·))(x / ‖x‖)` (`0` at `x = 0` or out
of range). -/
def meanSectionSupportFun {n : ℕ} (j : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1 then
    if hx : x = 0 then 0
    else ‖x‖ * grassmannRadonToOne n j h.2.1 (by omega) K.projVol (unitDir hx)
  else 0

private lemma meanSectionSupportFun_ne_zero {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    meanSectionSupportFun j K x =
      ‖x‖ * grassmannRadonToOne n j hj1 (by omega) K.projVol (unitDir hx) := by
  have hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1 := ⟨hn, hj1, hjn⟩
  rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
    dite_eq_right_of_eq_false (eq_false hx)]

private lemma meanSectionSupportFun_sphere {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    meanSectionSupportFun j K u.1 = grassmannRadonToOne n j hj1 (by omega) K.projVol u := by
  have hu0 : u.1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hus : unitDir hu0 = u := Subtype.ext (by change ‖u.1‖⁻¹ • u.1 = u.1; simp [hu_norm])
  rw [meanSectionSupportFun_ne_zero hn hj1 hjn K hu0, hus, hu_norm, one_mul]

private lemma meanSectionSupportFun_smul_of_nonneg {n j : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : 0 ≤ c) :
    meanSectionSupportFun j K (c • x) = c * meanSectionSupportFun j K x := by
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · by_cases hc0 : c = 0
    · subst hc0; simp [meanSectionSupportFun, hcond]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      by_cases hx0 : x = 0
      · subst hx0; simp [meanSectionSupportFun, hcond]
      · rw [meanSectionSupportFun_ne_zero hcond.1 hcond.2.1 hcond.2.2 K (smul_ne_zero hc0 hx0),
          meanSectionSupportFun_ne_zero hcond.1 hcond.2.1 hcond.2.2 K hx0,
          unitDir_smul_of_pos hx0 hc_pos, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  · simp [meanSectionSupportFun, hcond]

private lemma meanSectionSupportFun_one_eq {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    meanSectionSupportFun 1 K x = (K + (-K)).innerSupportFun x := by
  let E := EuclideanSpace ℝ (Fin n)
  have hrad (u : Metric.sphere (0 : E) 1) :
      grassmannRadonToOne n 1 le_rfl (by omega) K.projVol u =
        K.innerSupportFun u.1 + K.innerSupportFun (-u.1) := by
    have hconst : ∀ P : projectionGrassmannian E 1, P ∈ grassmannFiber n 1 u.1 →
        K.projVol P = K.innerSupportFun u.1 + K.innerSupportFun (-u.1) := fun P hP ↦ by
      rw [mem_grassmannFiber_iff] at hP
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hspan_le : ℝ ∙ u.1 ≤ LinearMap.range P.1.toLinearMap := fun z hz ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        exact ⟨c • u.1, by simp [map_smul, hP]⟩
      have hrange : LinearMap.range P.1.toLinearMap = ℝ ∙ u.1 :=
        (Submodule.eq_of_le_of_finrank_eq hspan_le (by
          rw [finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero u),
            finrank_range_of_mem_projectionGrassmannian P.2])).symm
      have hP_app (z : E) : P.1 z = ⟪u.1, z⟫ • u.1 := by
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hrange ▸ ⟨z, rfl⟩ : P.1 z ∈ ℝ ∙ u.1)
        have hadj : ⟪P.1 u.1, z⟫ = ⟪u.1, P.1 z⟫ := by
          simpa [show P.1.adjoint = P.1 from P.2.1] using
            (ContinuousLinearMap.adjoint_inner_right P.1 u.1 z).symm
        have hs_eq : s = ⟪u.1, z⟫ := by
          calc s = ⟪u.1, s • u.1⟫ := by
                rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
            _ = ⟪u.1, z⟫ := by rw [hs, ← hadj, hP]
        rw [← hs, hs_eq]
      let W := LinearMap.range P.1.toLinearMap
      have hmem (s : ℝ) : s • u.1 ∈ W := by
        change s • u.1 ∈ LinearMap.range P.1.toLinearMap
        rw [hrange]; exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
      let e : ℝ ≃ₗᵢ[ℝ] W :=
        { toFun := fun s ↦ ⟨s • u.1, hmem s⟩, invFun := fun y ↦ ⟪u.1, y.1⟫
          left_inv := fun s ↦ by
            change ⟪u.1, s • u.1⟫ = s
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
          right_inv := fun y ↦ Subtype.ext <| by
            obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hrange ▸ y.2 : y.1 ∈ ℝ ∙ u.1)
            change ⟪u.1, y.1⟫ • u.1 = y.1
            rw [← hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
          map_add' := fun a b ↦ Subtype.ext (add_smul a b u.1)
          map_smul' := fun c a ↦ Subtype.ext (by simp [mul_smul])
          norm_map' := fun s ↦ by change ‖s • u.1‖ = ‖s‖; rw [norm_smul, hu_norm, mul_one] }
      have hpre : e.toMeasurableEquiv ⁻¹' (Subtype.val ⁻¹' (P.1 '' (K : Set E)) : Set W) =
          Set.Icc (-K.innerSupportFun (-u.1)) (K.innerSupportFun u.1) := by
        ext s; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv,
          Set.mem_image, Set.mem_Icc]
        refine ⟨fun ⟨z, hz, hz_eq⟩ ↦ ?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
        · have hs_eq : ⟪u.1, z⟫ = s := by
            have h := congrArg (inner ℝ u.1) hz_eq
            change ⟪u.1, P.1 z⟫ = ⟪u.1, s • u.1⟫ at h
            rwa [hP_app, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              hu_norm, one_pow, mul_one, mul_one] at h
          rw [← hs_eq, real_inner_comm]
          have hneg : ⟪z, -u.1⟫ = -⟪z, u.1⟫ := inner_neg_right z u.1
          exact ⟨by linarith [K.inner_le_innerSupportFun (-u.1) hz, hneg],
            K.inner_le_innerSupportFun u.1 hz⟩
        · obtain ⟨z₁, hz₁, heq₁⟩ := K.exists_mem_inner_eq_innerSupportFun (-u.1)
          obtain ⟨z₂, hz₂, heq₂⟩ := K.exists_mem_inner_eq_innerSupportFun u.1
          have hconv : Convex ℝ ((fun z : E ↦ ⟪u.1, z⟫) '' (K : Set E)) :=
            K.convex.linear_image (innerSL ℝ u.1).toLinearMap
          have hm1 : -K.innerSupportFun (-u.1) ∈ (fun z : E ↦ ⟪u.1, z⟫) '' (K : Set E) :=
            ⟨z₁, hz₁, by
              dsimp only
              have h1 : ⟪z₁, -u.1⟫ = -⟪z₁, u.1⟫ := inner_neg_right z₁ u.1
              have h2 : ⟪u.1, z₁⟫ = ⟪z₁, u.1⟫ := real_inner_comm z₁ u.1
              linarith⟩
          have hm2 : K.innerSupportFun u.1 ∈ (fun z : E ↦ ⟪u.1, z⟫) '' (K : Set E) :=
            ⟨z₂, hz₂, (real_inner_comm z₂ u.1).trans heq₂⟩
          rcases hconv.ordConnected.out hm1 hm2 ⟨hs1, hs2⟩ with ⟨z, hz, rfl⟩
          exact ⟨z, hz, hP_app z⟩
      have hIcc_le : -K.innerSupportFun (-u.1) ≤ K.innerSupportFun u.1 := by
        obtain ⟨z₀, hz₀⟩ := K.nonempty
        have hneg : ⟪z₀, -u.1⟫ = -⟪z₀, u.1⟫ := inner_neg_right z₀ u.1
        linarith [K.inner_le_innerSupportFun u.1 hz₀, K.inner_le_innerSupportFun (-u.1) hz₀, hneg]
      rw [projVol_def]
      change (volume : Measure W).real (Subtype.val ⁻¹' (P.1 '' (K : Set E))) = _
      rw [Measure.real, ← e.measurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv),
        hpre, ← Measure.real, Real.volume_real_Icc_of_le hIcc_le]
      ring
    rw [grassmannRadonToOne_def]
    have hae : ∀ᵐ P ∂grassmannFiberMeasure n 1 le_rfl (by omega) u,
        K.projVol P = K.innerSupportFun u.1 + K.innerSupportFun (-u.1) := by
      filter_upwards [ae_mem_grassmannFiber_grassmannFiberMeasure n 1 le_rfl (by omega) u]
        with P hP using hconst P hP
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [innerSupportFun_add, innerSupportFun_neg]
  by_cases hx : x = 0
  · subst hx; simp [meanSectionSupportFun]
  · rw [meanSectionSupportFun_ne_zero hn le_rfl (by omega) K hx, hrad (unitDir hx), mul_add,
      ← K.innerSupportFun_smul_of_nonneg (unitDir hx).1 (norm_nonneg x),
      ← K.innerSupportFun_smul_of_nonneg (-(unitDir hx).1) (norm_nonneg x)]
    have hux : ‖x‖ • (unitDir hx).1 = x := unitDir_smul_norm hx
    have hnux : ‖x‖ • (-(unitDir hx).1) = -x := by rw [smul_neg, hux]
    change K.innerSupportFun (‖x‖ • (unitDir hx).1) +
        K.innerSupportFun (‖x‖ • (-(unitDir hx).1)) = _
    rw [hux, hnux]

private def rankSuccProj {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw1 : ‖w‖ = 1)
    (hw0 : (stdCoordProj n (j - 1) (by omega)).1 w = 0) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j := by
  let E := EuclideanSpace ℝ (Fin n)
  let P₀ := stdCoordProj n (j - 1) (by omega)
  let W_op : E →L[ℝ] E := (innerSL ℝ w).smulRight w
  refine ⟨P₀.1 + W_op, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add,
      show P₀.1.adjoint = P₀.1 from P₀.2.1]
    congr 1
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, ⟪w, y⟫ • w⟫ = ⟪⟪w, x⟫ • w, y⟫
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x w]
    ring
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    have hw_orth : ∀ y : E, ⟪w, P₀.1 y⟫ = 0 := fun y ↦ by
      have hadj : ⟪P₀.1 w, y⟫ = ⟪w, P₀.1 y⟫ := by
        simpa [show P₀.1.adjoint = P₀.1 from P₀.2.1] using
          (ContinuousLinearMap.adjoint_inner_right P₀.1 w y).symm
      rw [← hadj, hw0, inner_zero_left]
    change P₀.1 (P₀.1 x + ⟪w, x⟫ • w) + ⟪w, P₀.1 x + ⟪w, x⟫ • w⟫ • w = P₀.1 x + ⟪w, x⟫ • w
    rw [map_add, map_smul, hw0, smul_zero, add_zero, show P₀.1 (P₀.1 x) = P₀.1 x from
      congr($(P₀.2.2.1.eq) x), inner_add_right, hw_orth x, zero_add, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw1, one_pow, mul_one]
  · change LinearMap.trace ℝ E (P₀.1.toLinearMap + W_op.toLinearMap) = (j : ℝ)
    rw [map_add, P₀.2.2.2]
    have hW_tr : LinearMap.trace ℝ E W_op.toLinearMap = 1 := by
      have hfac : W_op.toLinearMap = (LinearMap.toSpanSingleton ℝ E w).comp (innerₛₗ ℝ w) :=
        LinearMap.ext fun x ↦ by simp [W_op]
      rw [hfac, LinearMap.trace_comp_comm']
      have hscal : (innerₛₗ ℝ w).comp (LinearMap.toSpanSingleton ℝ E w) = LinearMap.id :=
        LinearMap.ext fun c ↦ by simp [real_inner_smul_right, hw1]
      rw [hscal, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    rw [hW_tr, show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by norm_cast; omega]

private def sliceWidth {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (M : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (y : LinearMap.range (stdCoordProj n (j - 1) (by omega)).1.toLinearMap)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let P₀ := stdCoordProj n (j - 1) (by omega)
  let S : Set (EuclideanSpace ℝ (Fin n)) := (M : Set _) ∩ {z | P₀.1 z = y.1}
  sSup ((fun z ↦ ⟪z, v⟫) '' S) - sInf ((fun z ↦ ⟪z, v⟫) '' S)

private lemma sliceWidth_subadd {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (M : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (y : LinearMap.range (stdCoordProj n (j - 1) (by omega)).1.toLinearMap)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    sliceWidth hj2 hjn M y (v₁ + v₂) ≤
      sliceWidth hj2 hjn M y v₁ + sliceWidth hj2 hjn M y v₂ := by
  let P₀ := stdCoordProj n (j - 1) (by omega)
  let S : Set (EuclideanSpace ℝ (Fin n)) := (M : Set _) ∩ {z | P₀.1 z = y.1}
  dsimp only [sliceWidth]
  by_cases hS : S.Nonempty
  · have hcompS : IsCompact S :=
      M.isCompact.inter_right (isClosed_eq P₀.1.continuous continuous_const)
    have hbd (v : EuclideanSpace ℝ (Fin n)) :
        BddAbove ((fun z ↦ ⟪z, v⟫) '' S) ∧ BddBelow ((fun z ↦ ⟪z, v⟫) '' S) :=
      ⟨(hcompS.image (continuous_id.inner continuous_const)).bddAbove,
        (hcompS.image (continuous_id.inner continuous_const)).bddBelow⟩
    have hsup : sSup ((fun z ↦ ⟪z, v₁ + v₂⟫) '' S) ≤
        sSup ((fun z ↦ ⟪z, v₁⟫) '' S) + sSup ((fun z ↦ ⟪z, v₂⟫) '' S) := by
      refine csSup_le (hS.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only; rw [inner_add_right]
      exact add_le_add (le_csSup (hbd v₁).1 ⟨z, hz, rfl⟩) (le_csSup (hbd v₂).1 ⟨z, hz, rfl⟩)
    have hinf : sInf ((fun z ↦ ⟪z, v₁⟫) '' S) + sInf ((fun z ↦ ⟪z, v₂⟫) '' S) ≤
        sInf ((fun z ↦ ⟪z, v₁ + v₂⟫) '' S) := by
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only; rw [inner_add_right]
      exact add_le_add (csInf_le (hbd v₁).2 ⟨z, hz, rfl⟩) (csInf_le (hbd v₂).2 ⟨z, hz, rfl⟩)
    linarith
  · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have h0 (v : EuclideanSpace ℝ (Fin n)) :
        sSup ((fun z ↦ ⟪z, v⟫) '' ((M : Set _) ∩ {z | P₀.1 z = y.1})) -
          sInf ((fun z ↦ ⟪z, v⟫) '' ((M : Set _) ∩ {z | P₀.1 z = y.1})) = 0 := by
      change sSup ((fun z ↦ ⟪z, v⟫) '' S) - sInf ((fun z ↦ ⟪z, v⟫) '' S) = 0
      rw [hSe, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self]
    rw [h0 (v₁ + v₂), h0 v₁, h0 v₂, add_zero]

private def rankSuccUnit {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw1 : ‖w‖ = 1)
    (hw0 : (stdCoordProj n (j - 1) (by omega)).1 w = 0) :
    LinearMap.range (rankSuccProj hj2 hjn hw1 hw0).1.toLinearMap :=
  ⟨w, ⟨w, by
    change (stdCoordProj n (j - 1) (by omega)).1 w + ⟪w, w⟫ • w = w
    rw [hw0, zero_add, real_inner_self_eq_norm_sq, hw1, one_pow, one_smul]⟩⟩

private def sliceOrthoEquiv {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw1 : ‖w‖ = 1)
    (hw0 : (stdCoordProj n (j - 1) (by omega)).1 w = 0) :
    LinearMap.range (stdCoordProj n (j - 1) (by omega)).1.toLinearMap ≃ₗᵢ[ℝ]
      (ℝ ∙ rankSuccUnit hj2 hjn hw1 hw0)ᗮ where
  toFun y :=
    let P₀ := stdCoordProj n (j - 1) (by omega)
    have hPy : P₀.1 y.1 = y.1 := by
      obtain ⟨x, hx⟩ := y.2; rw [← hx]; exact congr($(P₀.2.2.1.eq) x)
    have hwy : ⟪w, y.1⟫ = 0 := by
      have hadj : ⟪P₀.1 w, y.1⟫ = ⟪w, P₀.1 y.1⟫ := by
        simpa [show P₀.1.adjoint = P₀.1 from P₀.2.1] using
          (ContinuousLinearMap.adjoint_inner_right P₀.1 w y.1).symm
      rw [← hPy, ← hadj, hw0, inner_zero_left]
    ⟨⟨y.1, ⟨y.1, by
      change P₀.1 y.1 + ⟪w, y.1⟫ • w = y.1
      rw [hPy, hwy, zero_smul, add_zero]⟩⟩,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hwy⟩
  invFun z :=
    let P₀ := stdCoordProj n (j - 1) (by omega)
    ⟨z.1.1, by
      obtain ⟨x, hx⟩ := z.1.2
      have hzx : ⟪w, z.1.1⟫ = 0 := by
        have hz' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2
        exact hz'
      have hP0w_x : ⟪w, P₀.1 x⟫ = 0 := by
        have hadj : ⟪P₀.1 w, x⟫ = ⟪w, P₀.1 x⟫ := by
          simpa [show P₀.1.adjoint = P₀.1 from P₀.2.1] using
            (ContinuousLinearMap.adjoint_inner_right P₀.1 w x).symm
        rw [← hadj, hw0, inner_zero_left]
      have hx_val : P₀.1 x + ⟪w, x⟫ • w = z.1.1 := hx
      have h0 : ⟪w, x⟫ = 0 := by
        have h1 : ⟪w, P₀.1 x + ⟪w, x⟫ • w⟫ = 0 := by rw [hx_val]; exact hzx
        rw [inner_add_right, hP0w_x, zero_add, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hw1, one_pow, mul_one] at h1
        exact h1
      exact ⟨x, by change P₀.1 x = z.1.1; rw [← hx_val, h0, zero_smul, add_zero]⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma norm_unit_orthCompl {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']

private lemma stdCoordProj_unit_orthCompl {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (stdCoordProj n k hk).1 (‖(stdCoordProj n k hk).1.orthCompl x‖⁻¹ •
      (stdCoordProj n k hk).1.orthCompl x) = 0 := by
  let P₀ := stdCoordProj n k hk
  simp only [map_smul, ContinuousLinearMap.orthCompl_apply]
  rw [map_sub, show P₀.1 (P₀.1 x) = P₀.1 x from congr($(P₀.2.2.1.eq) x), sub_self, smul_zero]

private lemma integrable_and_integral_sliceWidth {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (M : ConvexBody (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ sliceWidth hj2 hjn M y v) volume ∧
      ((stdCoordProj n (j - 1) (by omega)).1.orthCompl v = 0 →
        ∫ y, sliceWidth hj2 hjn M y v = 0) ∧
      (∀ hv : (stdCoordProj n (j - 1) (by omega)).1.orthCompl v ≠ 0,
        ∫ y, sliceWidth hj2 hjn M y v =
          ‖(stdCoordProj n (j - 1) (by omega)).1.orthCompl v‖ *
            M.projVol (rankSuccProj hj2 hjn (norm_unit_orthCompl hv)
              (stdCoordProj_unit_orthCompl (by omega) v))) := by
  let P₀ := stdCoordProj n (j - 1) (by omega)
  have hP0_idem (z : EuclideanSpace ℝ (Fin n)) : P₀.1 (P₀.1 z) = P₀.1 z := congr($(P₀.2.2.1.eq) z)
  have hP0_adj (a b : EuclideanSpace ℝ (Fin n)) : ⟪P₀.1 a, b⟫ = ⟪a, P₀.1 b⟫ := by
    simpa [show P₀.1.adjoint = P₀.1 from P₀.2.1] using
      (ContinuousLinearMap.adjoint_inner_right P₀.1 a b).symm
  have hv_split (y : LinearMap.range P₀.1.toLinearMap) {z : EuclideanSpace ℝ (Fin n)}
      (hz : P₀.1 z = y.1) : ⟪z, v⟫ = ⟪y.1, v⟫ + ⟪z, P₀.1.orthCompl v⟫ := by
    have hv_eq : v = P₀.1 v + P₀.1.orthCompl v := by simp [ContinuousLinearMap.orthCompl_apply]
    conv_lhs => rw [hv_eq, inner_add_right]
    rw [← hP0_adj, hz]
  have hsw_orth (y : LinearMap.range P₀.1.toLinearMap) :
      sliceWidth hj2 hjn M y v = sliceWidth hj2 hjn M y (P₀.1.orthCompl v) := by
    let S : Set (EuclideanSpace ℝ (Fin n)) := (M : Set _) ∩ {z | P₀.1 z = y.1}
    dsimp only [sliceWidth]
    by_cases hS : S.Nonempty
    · have hcompS : IsCompact S :=
        M.isCompact.inter_right (isClosed_eq P₀.1.continuous continuous_const)
      have hbd (u : EuclideanSpace ℝ (Fin n)) :
          BddAbove ((fun z ↦ ⟪z, u⟫) '' S) ∧ BddBelow ((fun z ↦ ⟪z, u⟫) '' S) :=
        ⟨(hcompS.image (continuous_id.inner continuous_const)).bddAbove,
          (hcompS.image (continuous_id.inner continuous_const)).bddBelow⟩
      have hsup : sSup ((fun z ↦ ⟪z, v⟫) '' S) =
          ⟪y.1, v⟫ + sSup ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) := by
        refine le_antisymm (csSup_le (hS.image _) ?_) ?_
        · rintro _ ⟨z, hz, rfl⟩
          have hle := le_csSup (hbd (P₀.1.orthCompl v)).1 ⟨z, hz, rfl⟩
          have hsp := hv_split y hz.2; linarith
        · have hsub : sSup ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) ≤
              sSup ((fun z ↦ ⟪z, v⟫) '' S) - ⟪y.1, v⟫ := by
            refine csSup_le (hS.image _) ?_
            rintro _ ⟨z, hz, rfl⟩
            have hle := le_csSup (hbd v).1 ⟨z, hz, rfl⟩
            have hsp := hv_split y hz.2; linarith
          linarith
      have hinf : sInf ((fun z ↦ ⟪z, v⟫) '' S) =
          ⟪y.1, v⟫ + sInf ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) := by
        refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
        · have hsub : sInf ((fun z ↦ ⟪z, v⟫) '' S) - ⟪y.1, v⟫ ≤
              sInf ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) := by
            refine le_csInf (hS.image _) ?_
            rintro _ ⟨z, hz, rfl⟩
            have hle := csInf_le (hbd v).2 ⟨z, hz, rfl⟩
            have hsp := hv_split y hz.2; linarith
          linarith
        · rintro _ ⟨z, hz, rfl⟩
          have hle := csInf_le (hbd (P₀.1.orthCompl v)).2 ⟨z, hz, rfl⟩
          have hsp := hv_split y hz.2; linarith
      rw [hsup, hinf]; ring
    · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      have h0 (u : EuclideanSpace ℝ (Fin n)) :
          sSup ((fun z ↦ ⟪z, u⟫) '' ((M : Set _) ∩ {z | P₀.1 z = y.1})) -
            sInf ((fun z ↦ ⟪z, u⟫) '' ((M : Set _) ∩ {z | P₀.1 z = y.1})) = 0 := by
        change sSup ((fun z ↦ ⟪z, u⟫) '' S) - sInf ((fun z ↦ ⟪z, u⟫) '' S) = 0
        rw [hSe, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self]
      rw [h0 v, h0 (P₀.1.orthCompl v)]
  by_cases hv : P₀.1.orthCompl v = 0
  · have hzero : (fun y ↦ sliceWidth hj2 hjn M y v) = 0 := funext fun y ↦ by
      rw [hsw_orth y]
      let S : Set (EuclideanSpace ℝ (Fin n)) := (M : Set _) ∩ {z | P₀.1 z = y.1}
      dsimp only [sliceWidth]
      by_cases hS : S.Nonempty
      · have himg0 : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, P₀.1.orthCompl v⟫) '' S = {0} := by
          ext r; simp only [hv, inner_zero_right, Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hS.some, hS.some_mem, hr.symm⟩⟩
        rw [himg0, csSup_singleton, csInf_singleton, sub_self]; rfl
      · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
        change sSup ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) -
          sInf ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) = 0
        rw [hSe, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self]
    rw [hzero]
    exact ⟨integrable_zero _ _ volume, fun _ ↦ integral_zero _ _, fun hne ↦ absurd hv hne⟩
  · have hw1 := norm_unit_orthCompl hv
    have hw0 := stdCoordProj_unit_orthCompl (k := j - 1) (by omega) v
    let P := rankSuccProj hj2 hjn hw1 hw0
    let wV := rankSuccUnit hj2 hjn hw1 hw0
    have hwV : ‖wV‖ = 1 := hw1
    let eV := sliceOrthoEquiv hj2 hjn hw1 hw0
    let imgM : Set (LinearMap.range P.1.toLinearMap) := Subtype.val ⁻¹' (P.1 '' (M : Set _))
    have hcomp_img : IsCompact imgM := by
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] LinearMap.range P.1.toLinearMap :=
        P.1.codRestrict (LinearMap.range P.1.toLinearMap) fun x ↦ ⟨x, rfl⟩
      have heq : imgM = L '' (M : Set _) := Set.ext fun _ ↦
        ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
          fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
      rw [heq]; exact M.isCompact.image L.continuous
    have hsec (y : LinearMap.range P₀.1.toLinearMap) :
        sliceWidth hj2 hjn M y v =
          ‖P₀.1.orthCompl v‖ * (volume : Measure ℝ).real
            {s : ℝ | ((eV y : (ℝ ∙ wV)ᗮ) : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM} := by
      rw [hsw_orth y]
      let w := ‖P₀.1.orthCompl v‖⁻¹ • P₀.1.orthCompl v
      let S : Set (EuclideanSpace ℝ (Fin n)) := (M : Set _) ∩ {z | P₀.1 z = y.1}
      have hPy : P₀.1 y.1 = y.1 := by
        obtain ⟨x, hx⟩ := y.2; rw [← hx]; exact hP0_idem x
      have hwy : ⟪w, y.1⟫ = 0 := by rw [← hPy, ← hP0_adj, hw0, inner_zero_left]
      have hsec_eq :
          {s : ℝ | ((eV y : (ℝ ∙ wV)ᗮ) : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM} =
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, w⟫) '' S := by
        ext s; simp only [imgM, Set.mem_preimage, Set.mem_image, S]
        change (∃ z ∈ (M : Set _), P₀.1 z + ⟪w, z⟫ • w = y.1 + s • w) ↔
          ∃ z ∈ (M : Set _) ∩ {z | P₀.1 z = y.1}, ⟪z, w⟫ = s
        constructor
        · rintro ⟨z, hz, hz_eq⟩
          have hP0z : P₀.1 z = y.1 := by
            have h := congrArg P₀.1 hz_eq
            rw [map_add, map_smul, hw0, smul_zero, add_zero, hP0_idem,
              map_add, map_smul, hPy, hw0, smul_zero, add_zero] at h
            exact h
          have hzw : ⟪z, w⟫ = s := by
            have h := congrArg (inner ℝ w) hz_eq
            have hLHS : ⟪w, (P.1 z : EuclideanSpace ℝ (Fin n))⟫ = ⟪w, z⟫ := by
              change ⟪w, P₀.1 z + ⟪w, z⟫ • w⟫ = ⟪w, z⟫
              rw [inner_add_right, hP0z, hwy, zero_add, real_inner_smul_right,
                real_inner_self_eq_norm_sq, hw1, one_pow, mul_one]
            have hRHS : ⟪w, y.1 + s • w⟫ = s := by
              rw [inner_add_right, hwy, zero_add, real_inner_smul_right,
                real_inner_self_eq_norm_sq, hw1, one_pow, mul_one]
            change ⟪w, (P.1 z : EuclideanSpace ℝ (Fin n))⟫ = ⟪w, y.1 + s • w⟫ at h
            rw [hLHS, hRHS, real_inner_comm] at h
            exact h
          exact ⟨z, ⟨hz, hP0z⟩, hzw⟩
        · rintro ⟨z, ⟨hz, hP0z⟩, rfl⟩
          exact ⟨z, hz, by rw [hP0z, real_inner_comm]⟩
      rw [hsec_eq]
      have hconvS : Convex ℝ S :=
        M.convex.inter ((convex_singleton y.1).linear_preimage P₀.1.toLinearMap)
      have hcompS : IsCompact S :=
        M.isCompact.inter_right (isClosed_eq P₀.1.continuous continuous_const)
      dsimp only [sliceWidth]
      by_cases hS : S.Nonempty
      · have hconvImg : Convex ℝ ((fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, w⟫) '' S) := by
          rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, w⟫) = (innerSL ℝ w).toLinearMap from
            funext fun z ↦ (real_inner_comm w z)]
          exact hconvS.linear_image _
        have hcompImg : IsCompact ((fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, w⟫) '' S) :=
          hcompS.image (continuous_id.inner continuous_const)
        have hneImg : ((fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, w⟫) '' S).Nonempty := hS.image _
        have hIcc : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, w⟫) '' S =
            Set.Icc (sInf ((fun z ↦ ⟪z, w⟫) '' S)) (sSup ((fun z ↦ ⟪z, w⟫) '' S)) :=
          Set.Subset.antisymm
            (fun r hr ↦ ⟨csInf_le hcompImg.bddBelow hr, le_csSup hcompImg.bddAbove hr⟩)
            (hconvImg.ordConnected.out (hcompImg.sInf_mem hneImg) (hcompImg.sSup_mem hneImg))
        rw [hIcc, Real.volume_real_Icc_of_le
          (csInf_le hcompImg.bddBelow (hcompImg.sSup_mem hneImg))]
        have hv_eq : P₀.1.orthCompl v = ‖P₀.1.orthCompl v‖ • w := by
          change P₀.1.orthCompl v = ‖P₀.1.orthCompl v‖ • (‖P₀.1.orthCompl v‖⁻¹ • P₀.1.orthCompl v)
          rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hv).ne', one_smul]
        have hbd (u : EuclideanSpace ℝ (Fin n)) :
            BddAbove ((fun z ↦ ⟪z, u⟫) '' S) ∧ BddBelow ((fun z ↦ ⟪z, u⟫) '' S) :=
          ⟨(hcompS.image (continuous_id.inner continuous_const)).bddAbove,
            (hcompS.image (continuous_id.inner continuous_const)).bddBelow⟩
        have hnorm_pos : 0 < ‖P₀.1.orthCompl v‖ := norm_pos_iff.mpr hv
        have hzw_eq (z : EuclideanSpace ℝ (Fin n)) :
            ⟪z, P₀.1.orthCompl v⟫ = ‖P₀.1.orthCompl v‖ * ⟪z, w⟫ := by
          conv_lhs => rw [hv_eq]
          exact real_inner_smul_right z w _
        have hsup_eq : sSup ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) =
            ‖P₀.1.orthCompl v‖ * sSup ((fun z ↦ ⟪z, w⟫) '' S) := by
          refine le_antisymm (csSup_le (hS.image _) ?_) ?_
          · rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hzw_eq z]
            exact mul_le_mul_of_nonneg_left (le_csSup (hbd w).1 ⟨z, hz, rfl⟩) hnorm_pos.le
          · rw [← le_div_iff₀' hnorm_pos]; refine csSup_le hneImg ?_
            rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [le_div_iff₀' hnorm_pos, ← hzw_eq z]
            exact le_csSup (hbd (P₀.1.orthCompl v)).1 ⟨z, hz, rfl⟩
        have hinf_eq : sInf ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) =
            ‖P₀.1.orthCompl v‖ * sInf ((fun z ↦ ⟪z, w⟫) '' S) := by
          refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
          · rw [← div_le_iff₀' hnorm_pos]; refine le_csInf hneImg ?_
            rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [div_le_iff₀' hnorm_pos, ← hzw_eq z]
            exact csInf_le (hbd (P₀.1.orthCompl v)).2 ⟨z, hz, rfl⟩
          · rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hzw_eq z]
            exact mul_le_mul_of_nonneg_left (csInf_le (hbd w).2 ⟨z, hz, rfl⟩) hnorm_pos.le
        rw [hsup_eq, hinf_eq]; ring
      · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
        change sSup ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) -
          sInf ((fun z ↦ ⟪z, P₀.1.orthCompl v⟫) '' S) = _
        simp only [hSe, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self,
          Measure.real, measure_empty, ENNReal.toReal_zero, mul_zero]
    have hnm : NullMeasurableSet imgM volume := hcomp_img.measurableSet.nullMeasurableSet
    have hfub := TauCeti.volume_eq_lintegral_volume_lineSection
      (E := LinearMap.range P.1.toLinearMap) wV hwV hnm
    have hfin : (volume : Measure (LinearMap.range P.1.toLinearMap)) imgM < ⊤ :=
      hcomp_img.measure_lt_top
    have hint_ae : ∀ᵐ z : (ℝ ∙ wV)ᗮ ∂volume,
        (volume : Measure ℝ) {s : ℝ | (z : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM} < ⊤ :=
      TauCeti.ae_volume_lineSection_lt_top wV hwV hnm hfin.ne
    have heq_lint : (∫⁻ z : (ℝ ∙ wV)ᗮ, ENNReal.ofReal ((volume : Measure ℝ).real
          {s : ℝ | (z : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM})) =
        (volume : Measure (LinearMap.range P.1.toLinearMap)) imgM := by
      rw [hfub]; refine lintegral_congr_ae ?_
      filter_upwards [hint_ae] with z hz; exact ENNReal.ofReal_toReal hz.ne
    have hint_orth : Integrable
        (fun z : (ℝ ∙ wV)ᗮ ↦ (volume : Measure ℝ).real
          {s : ℝ | (z : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM}) volume := by
      refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable
        (TauCeti.aemeasurable_volume_lineSection wV hwV hnm)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ measureReal_nonneg), heq_lint]
      exact hfin
    have heV_int : Integrable (fun y : LinearMap.range P₀.1.toLinearMap ↦
        (volume : Measure ℝ).real
          {s : ℝ | ((eV y : (ℝ ∙ wV)ᗮ) : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM})
        volume :=
      (eV.measurePreserving.integrable_comp_emb eV.toMeasurableEquiv.measurableEmbedding).2
        hint_orth
    have heq_fn : (fun y : LinearMap.range P₀.1.toLinearMap ↦ sliceWidth hj2 hjn M y v) =
        fun y ↦ ‖P₀.1.orthCompl v‖ * (volume : Measure ℝ).real
          {s : ℝ | ((eV y : (ℝ ∙ wV)ᗮ) : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM} :=
      funext hsec
    refine ⟨heq_fn ▸ heV_int.const_mul _, fun h0 ↦ absurd h0 hv, fun _ ↦ ?_⟩
    rw [heq_fn, integral_const_mul]; congr 1
    have hint_eq := eV.measurePreserving.integral_comp eV.toMeasurableEquiv.measurableEmbedding
      (fun z : (ℝ ∙ wV)ᗮ ↦ (volume : Measure ℝ).real
        {s : ℝ | (z : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM})
    have hnonneg : 0 ≤ ∫ z : (ℝ ∙ wV)ᗮ, (volume : Measure ℝ).real
        {s : ℝ | (z : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM} :=
      integral_nonneg fun _ ↦ measureReal_nonneg
    have hofReal : ENNReal.ofReal (∫ z : (ℝ ∙ wV)ᗮ, (volume : Measure ℝ).real
          {s : ℝ | (z : LinearMap.range P.1.toLinearMap) + s • wV ∈ imgM}) =
        (volume : Measure (LinearMap.range P.1.toLinearMap)) imgM :=
      (ofReal_integral_eq_lintegral_ofReal hint_orth
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)).trans heq_lint
    have hvol_eq : M.projVol P =
        ((volume : Measure (LinearMap.range P.1.toLinearMap)) imgM).toReal := by
      rw [projVol_def]; rfl
    exact hint_eq.trans ((ENNReal.toReal_ofReal hnonneg).symm.trans
      (congrArg ENNReal.toReal hofReal |>.trans hvol_eq.symm))

private def sliceAvg {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
  ∫ z, sliceWidth hj2 hjn (K.map (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap) z
    ((orthToLinearIsometryEquiv Q).symm x)

private lemma orthToLinearIsometryEquiv_mul_apply {n : ℕ}
    (Q R : Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthToLinearIsometryEquiv (Q * R) x =
      orthToLinearIsometryEquiv Q (orthToLinearIsometryEquiv R x) := by
  rw [map_mul]; rfl

private lemma sliceAvg_eq_const_mul_meanSectionSupportFun {n j : ℕ} (hj2 : 2 ≤ j)
    (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (∀ x, Integrable (sliceAvg hj2 hjn K x) (orthogonalHaarProbMeasure n)) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, (∫ Q, sliceAvg hj2 hjn K x Q ∂orthogonalHaarProbMeasure n) =
        c₀ * meanSectionSupportFun j K x := by
  have hn1 : 1 ≤ n := by omega
  let γ := orthogonalHaarProbMeasure n
  let P₀ := stdCoordProj n (j - 1) (by omega)
  let fOrth : EuclideanSpace ℝ (Fin n) → Matrix.orthogonalGroup (Fin n) ℝ →
      EuclideanSpace ℝ (Fin n) := fun x Q ↦ P₀.1.orthCompl ((orthToLinearIsometryEquiv Q).symm x)
  have hfOrth_cont (x : EuclideanSpace ℝ (Fin n)) : Continuous (fOrth x) := by
    have hUinv_cont : Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (orthToLinearIsometryEquiv Q).symm x := by
      have heq : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
          (orthToLinearIsometryEquiv Q).symm x) =
          fun Q ↦ (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap x := funext fun Q ↦ by
        change (orthToLinearIsometryEquiv Q).symm x = orthToLinearIsometryEquiv Q⁻¹ x
        rw [map_inv]; rfl
      rw [heq]; exact ((continuous_orthToLinearIsometryEquiv n).comp continuous_inv).clm_apply
        continuous_const
    exact P₀.1.orthCompl.continuous.comp hUinv_cont
  have hw0_proof (x : EuclideanSpace ℝ (Fin n)) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
      P₀.1 (‖fOrth x Q‖⁻¹ • fOrth x Q) = 0 :=
    stdCoordProj_unit_orthCompl (by omega) ((orthToLinearIsometryEquiv Q).symm x)
  obtain ⟨R_K, hRK_pos, hRK_sub⟩ : ∃ R_K : ℝ, 0 < R_K ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R_K := by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let Mbound : ℝ := unitBallVol j * R_K ^ j
  have hMbound : 0 ≤ Mbound ∧
      ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j, K.projVol P ≤ Mbound := by
    refine ⟨mul_nonneg (unitBallVol_pos j).le (pow_nonneg hRK_pos.le j), fun P ↦ ?_⟩
    calc K.projVol P
        ≤ (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hRK_pos.le).projVol P :=
          projVol_mono (fun x hx ↦ by
            change x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hRK_pos.le : Set _)
            rw [coe_closedBall]; exact hRK_sub hx) P
      _ = Mbound := projVol_closedBall 0 hRK_pos.le P
  have hslice_eq (x : EuclideanSpace ℝ (Fin n)) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
      sliceAvg hj2 hjn K x Q =
        if hQ : fOrth x Q = 0 then 0
        else ‖fOrth x Q‖ * K.projVol
          (orthConjProj Q (rankSuccProj hj2 hjn (norm_unit_orthCompl hQ) (hw0_proof x Q))) := by
    let MQ := K.map (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap
    obtain ⟨_, h0, hne⟩ := integrable_and_integral_sliceWidth hj2 hjn MQ
      ((orthToLinearIsometryEquiv Q).symm x)
    by_cases hQ : fOrth x Q = 0
    · rw [dite_eq_left_of_eq_true (eq_true hQ)]; exact h0 hQ
    · rw [dite_eq_right_of_eq_false (eq_false hQ)]
      change ∫ z, sliceWidth hj2 hjn MQ z ((orthToLinearIsometryEquiv Q).symm x) = _
      rw [hne hQ]
      congr 1
      have hmap_eq : MQ =
          K.map (orthToLinearIsometryEquiv Q⁻¹).toLinearIsometry.toContinuousLinearMap := rfl
      rw [hmap_eq, ← projVol_orth Q⁻¹ K]
      congr 1
      rw [← orthConjProj_mul, inv_mul_cancel, orthConjProj_one]
  have hslice_cont (x : EuclideanSpace ℝ (Fin n)) : Continuous (sliceAvg hj2 hjn K x) := by
    rw [continuous_iff_continuousAt]; intro Q₀
    by_cases h0 : fOrth x Q₀ = 0
    · have h0_val : sliceAvg hj2 hjn K x Q₀ = 0 := by
        rw [hslice_eq x Q₀, dite_eq_left_of_eq_true (eq_true h0)]
      rw [ContinuousAt, h0_val, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun Q ↦ ‖fOrth x Q‖ * Mbound)
          (fun _ ↦ norm_nonneg _) (fun Q ↦ ?_) ?_
      · rw [Real.norm_eq_abs, hslice_eq x Q]
        by_cases hQx : fOrth x Q = 0
        · rw [dite_eq_left_of_eq_true (eq_true hQx), hQx, norm_zero, abs_zero, zero_mul]
        · rw [dite_eq_right_of_eq_false (eq_false hQx), abs_mul, abs_norm,
            abs_of_nonneg (K.projVol_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hMbound.2 _) (norm_nonneg _)
      · have hc : Continuous fun Q ↦ ‖fOrth x Q‖ * Mbound :=
          (continuous_norm.comp (hfOrth_cont x)).mul continuous_const
        simpa only [h0, norm_zero, zero_mul] using hc.tendsto Q₀
    · have hop : IsOpen {Q | fOrth x Q ≠ 0} :=
        (isClosed_eq (hfOrth_cont x) continuous_const).isOpen_compl
      have hnhds : {Q | fOrth x Q ≠ 0} ∈ 𝓝 Q₀ := hop.mem_nhds h0
      let w_raw : Matrix.orthogonalGroup (Fin n) ℝ → EuclideanSpace ℝ (Fin n) :=
        fun Q ↦ ‖fOrth x Q‖⁻¹ • fOrth x Q
      have hw_cont : ContinuousAt w_raw Q₀ :=
        (((continuous_norm.comp (hfOrth_cont x)).continuousAt.inv₀
          (norm_ne_zero_iff.mpr h0)).smul (hfOrth_cont x).continuousAt)
      let P_raw : Matrix.orthogonalGroup (Fin n) ℝ →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun Q ↦
        P₀.1 + (innerSL ℝ (w_raw Q)).smulRight (w_raw Q)
      have hP_raw_cont : ContinuousAt P_raw Q₀ :=
        continuousAt_const.add
          (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))).continuous.comp
            ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous)).continuousAt.comp hw_cont
            |>.clm_apply hw_cont)
      let g_raw : Matrix.orthogonalGroup (Fin n) ℝ →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun Q ↦
        let U := orthToLinearIsometryEquiv Q
        U.toContinuousLinearMap.comp ((P_raw Q).comp U.symm.toContinuousLinearMap)
      have hg_raw_cont : ContinuousAt g_raw Q₀ := by
        have hU_cont : Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
            (orthToLinearIsometryEquiv Q).toContinuousLinearMap :=
          continuous_orthToLinearIsometryEquiv n
        have hUinv_cont : Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
            (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap := by
          have heq : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
              (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap) =
              fun Q ↦ (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap := funext fun Q ↦
            ContinuousLinearMap.ext fun z ↦ by
              change (orthToLinearIsometryEquiv Q).symm z = orthToLinearIsometryEquiv Q⁻¹ z
              rw [map_inv]; rfl
          rw [heq]; exact hU_cont.comp continuous_inv
        exact hU_cont.continuousAt.clm_comp (hP_raw_cont.clm_comp hUinv_cont.continuousAt)
      have hg_all : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, fOrth x Q ≠ 0 →
          g_raw Q ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j := fun Q hQ ↦
        (orthConjProj Q (rankSuccProj hj2 hjn (norm_unit_orthCompl hQ) (hw0_proof x Q))).2
      let proj_fun : Matrix.orthogonalGroup (Fin n) ℝ →
          projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j := fun Q ↦
        if hQ : fOrth x Q = 0 then stdCoordProj n j (by omega)
        else ⟨g_raw Q, hg_all Q hQ⟩
      have hproj_cont : ContinuousAt proj_fun Q₀ := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        refine ContinuousAt.congr hg_raw_cont ?_
        filter_upwards [hnhds] with Q hQ
        change g_raw Q = (proj_fun Q).1
        dsimp only [proj_fun]; rw [dite_eq_right_of_eq_false (eq_false hQ)]
      have hcongr : sliceAvg hj2 hjn K x =ᶠ[𝓝 Q₀]
          fun Q ↦ ‖fOrth x Q‖ * K.projVol (proj_fun Q) := by
        filter_upwards [hnhds] with Q hQ
        rw [hslice_eq x Q, dite_eq_right_of_eq_false (eq_false hQ)]
        congr 2; apply Subtype.ext; apply ContinuousLinearMap.ext fun z ↦ ?_
        dsimp only [proj_fun]; rw [dite_eq_right_of_eq_false (eq_false hQ)]
        change (orthConjProj Q
          (rankSuccProj hj2 hjn (norm_unit_orthCompl hQ) (hw0_proof x Q))).1 z = g_raw Q z
        rw [orthConjProj_apply]; rfl
      refine ContinuousAt.congr ?_ hcongr.symm
      exact (continuous_norm.comp (hfOrth_cont x)).continuousAt.mul
        ((continuous_projVol_right K).continuousAt.comp hproj_cont)
  have hint_slice (x : EuclideanSpace ℝ (Fin n)) : Integrable (sliceAvg hj2 hjn K x) γ :=
    (hslice_cont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
  have heLast_norm : ‖eLast‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let c₀ : ℝ := ∫ Q, ‖fOrth eLast Q‖ ∂γ
  have hc0_cont : Continuous fun Q ↦ ‖fOrth eLast Q‖ := continuous_norm.comp (hfOrth_cont eLast)
  have hP0_eLast : P₀.1 eLast = 0 := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    rw [stdCoordProj_apply_ofLp]
    by_cases hi : i.1 < j - 1
    · have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hi, eLast, hne]
    · simp [hi]
  have hc0_pos : 0 < c₀ := by
    have hval1 : ‖fOrth eLast 1‖ = 1 := by
      have h1_symm : (orthToLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm
          eLast = eLast := by
        have h1 : orthToLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin n) ℝ) eLast =
            eLast := by rw [map_one]; rfl
        exact (orthToLinearIsometryEquiv 1).injective
          (by rw [LinearIsometryEquiv.apply_symm_apply, h1])
      have hf1 : fOrth eLast 1 = eLast := by
        change P₀.1.orthCompl ((orthToLinearIsometryEquiv 1).symm eLast) = eLast
        rw [h1_symm, ContinuousLinearMap.orthCompl_apply, hP0_eLast, sub_zero]
      rw [hf1, heLast_norm]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _)
      (hc0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hop : IsOpen {Q : Matrix.orthogonalGroup (Fin n) ℝ | 0 < ‖fOrth eLast Q‖} :=
      isOpen_lt continuous_const hc0_cont
    have h1_mem : (1 : Matrix.orthogonalGroup (Fin n) ℝ) ∈
        {Q : Matrix.orthogonalGroup (Fin n) ℝ | 0 < ‖fOrth eLast Q‖} := by
      change 0 < ‖fOrth eLast 1‖; rw [hval1]; exact zero_lt_one
    exact lt_of_lt_of_le (hop.measure_pos γ ⟨1, h1_mem⟩) (measure_mono fun Q hQ ↦ ne_of_gt hQ)
  have hc0_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (∫ Q, ‖fOrth u.1 Q‖ ∂γ) = c₀ := by
    let e0n : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ)
    let eLastS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨eLast, mem_sphere_zero_iff_norm.mpr heLast_norm⟩
    let R : Matrix.orthogonalGroup (Fin n) ℝ :=
      orthOfSphereVec hn1 u * (orthOfSphereVec hn1 eLastS)⁻¹
    have hRe : orthToLinearIsometryEquiv R eLast = u.1 := by
      rw [orthToLinearIsometryEquiv_mul_apply, map_inv]
      change orthToLinearIsometryEquiv (orthOfSphereVec hn1 u)
        ((orthToLinearIsometryEquiv (orthOfSphereVec hn1 eLastS)).symm eLast) = u.1
      have h1 : orthToLinearIsometryEquiv (orthOfSphereVec hn1 eLastS) e0n = eLast :=
        orthToLinearIsometryEquiv_orthOfSphereVec hn1 eLastS
      have h2 : (orthToLinearIsometryEquiv (orthOfSphereVec hn1 eLastS)).symm eLast = e0n :=
        (orthToLinearIsometryEquiv (orthOfSphereVec hn1 eLastS)).injective
          (by rw [LinearIsometryEquiv.apply_symm_apply, h1])
      rw [h2, orthToLinearIsometryEquiv_orthOfSphereVec]
    have hfn : (fun Q ↦ ‖fOrth u.1 Q‖) ∘ (R * ·) = fun Q ↦ ‖fOrth eLast Q‖ := funext fun Q ↦ by
      simp only [Function.comp_apply, fOrth]
      have hinv : (orthToLinearIsometryEquiv (R * Q)).symm u.1 =
          (orthToLinearIsometryEquiv Q).symm eLast :=
        (orthToLinearIsometryEquiv (R * Q)).injective (by
          rw [LinearIsometryEquiv.apply_symm_apply, orthToLinearIsometryEquiv_mul_apply,
            LinearIsometryEquiv.apply_symm_apply, hRe])
      rw [hinv]
    have hmul := integral_mul_left_eq_self (μ := γ) (fun Q ↦ ‖fOrth u.1 Q‖) R
    change (∫ Q, ((fun Q ↦ ‖fOrth u.1 Q‖) ∘ (R * ·)) Q ∂γ) = _ at hmul
    rw [hfn] at hmul; exact hmul.symm
  have hrad_sphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ∫ Q, sliceAvg hj2 hjn K u.1 Q ∂γ =
        c₀ * grassmannRadonToOne n j (by omega) (by omega) K.projVol u := by
    let P_def : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j :=
      rankSuccProj hj2 hjn heLast_norm hP0_eLast
    let ψ : Matrix.orthogonalGroup (Fin n) ℝ →
        projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j := fun Q ↦
      if hQ : fOrth u.1 Q = 0 then orthConjProj Q P_def
      else orthConjProj Q (rankSuccProj hj2 hjn (norm_unit_orthCompl hQ) (hw0_proof u.1 Q))
    have hψ_meas : Measurable ψ := by
      refine Measurable.subtype_mk ?_
      have hset : MeasurableSet {Q : Matrix.orthogonalGroup (Fin n) ℝ | fOrth u.1 Q = 0} :=
        (isClosed_eq (hfOrth_cont u.1) continuous_const).measurableSet
      let g_op : Matrix.orthogonalGroup (Fin n) ℝ →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun Q ↦
        (orthToLinearIsometryEquiv Q).toContinuousLinearMap.comp
          ((P₀.1 + (innerSL ℝ (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)).smulRight
            (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)).comp
            (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap)
      have hψ_coe : (fun Q ↦ (ψ Q).1) =
          fun Q ↦ if fOrth u.1 Q = 0 then (orthConjProj Q P_def).1 else g_op Q := funext fun Q ↦ by
        by_cases hQ : fOrth u.1 Q = 0
        · dsimp only [ψ]
          rw [dite_eq_left_of_eq_true (eq_true hQ)]; simp only [hQ, ↓reduceIte]
        · dsimp only [ψ]
          rw [dite_eq_right_of_eq_false (eq_false hQ)]; simp only [hQ, ↓reduceIte]
          refine ContinuousLinearMap.ext fun z ↦ ?_
          rw [orthConjProj_apply]
          have hinv : (orthToLinearIsometryEquiv Q).symm z = orthToLinearIsometryEquiv Q⁻¹ z := by
            rw [map_inv]; rfl
          change orthToLinearIsometryEquiv Q
              ((P₀.1 + (innerSL ℝ (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)).smulRight
                (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)) ((orthToLinearIsometryEquiv Q).symm z)) =
            orthToLinearIsometryEquiv Q
              ((P₀.1 + (innerSL ℝ (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)).smulRight
                (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)) (orthToLinearIsometryEquiv Q⁻¹ z))
          rw [hinv]
      change Measurable fun Q ↦ (ψ Q).1
      rw [hψ_coe]
      let F_op : ℝ × (EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun p ↦
        (orthToLinearIsometryEquiv p.2.2).toContinuousLinearMap.comp
          ((P₀.1 + (innerSL ℝ (p.1 • p.2.1)).smulRight (p.1 • p.2.1)).comp
            (orthToLinearIsometryEquiv p.2.2⁻¹).toContinuousLinearMap)
      have hF_cont : Continuous F_op := by
        have hw_c : Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin n) ×
            Matrix.orthogonalGroup (Fin n) ℝ) ↦ p.1 • p.2.1 :=
          continuous_fst.smul (continuous_fst.comp continuous_snd)
        have hP_c : Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin n) ×
            Matrix.orthogonalGroup (Fin n) ℝ) ↦
            P₀.1 + (innerSL ℝ (p.1 • p.2.1)).smulRight (p.1 • p.2.1) :=
          continuous_const.add
            ((((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin n))).continuous.comp
              (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous).comp hw_c).clm_apply hw_c)
        have hU_c : Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin n) ×
            Matrix.orthogonalGroup (Fin n) ℝ) ↦
            (orthToLinearIsometryEquiv p.2.2).toContinuousLinearMap :=
          (continuous_orthToLinearIsometryEquiv n).comp (continuous_snd.comp continuous_snd)
        have hUi_c : Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin n) ×
            Matrix.orthogonalGroup (Fin n) ℝ) ↦
            (orthToLinearIsometryEquiv p.2.2⁻¹).toContinuousLinearMap :=
          ((continuous_orthToLinearIsometryEquiv n).comp continuous_inv).comp
            (continuous_snd.comp continuous_snd)
        exact hU_c.clm_comp (hP_c.clm_comp hUi_c)
      have hg_meas : Measurable g_op :=
        hF_cont.measurable.comp
          (((continuous_norm.comp (hfOrth_cont u.1)).measurable.inv).prodMk
            ((hfOrth_cont u.1).measurable.prodMk measurable_id))
      exact Measurable.ite hset
        (measurable_subtype_coe.comp (measurable_orthConjProj_left P_def)) hg_meas
    let ρ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ≥0∞ := fun Q ↦
      ENNReal.ofReal (c₀⁻¹ * ‖fOrth u.1 Q‖)
    have hρ_meas : Measurable ρ :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_norm.comp
        (hfOrth_cont u.1))).measurable
    let ν := γ.withDensity ρ
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hint_ρ : Integrable (fun Q ↦ c₀⁻¹ * ‖fOrth u.1 Q‖) γ :=
        (continuous_const.mul (continuous_norm.comp
          (hfOrth_cont u.1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hl_eq : ∫⁻ Q, ρ Q ∂γ = ENNReal.ofReal (∫ Q, c₀⁻¹ * ‖fOrth u.1 Q‖ ∂γ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_ρ
          (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hc0_pos.le)
            (norm_nonneg _))).symm
      rw [hl_eq, integral_const_mul, hc0_eq u, inv_mul_cancel₀ hc0_pos.ne', ENNReal.ofReal_one]
    let μ := ν.map ψ
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).2 hν_prob
    have hμ_supp : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ψ Q ∈ grassmannFiber n j u.1 := by
      intro Q; rw [mem_grassmannFiber_iff]
      let U := orthToLinearIsometryEquiv Q
      let v := U.symm u.1
      have hvu : U v = u.1 := U.apply_symm_apply u.1
      by_cases hQ : fOrth u.1 Q = 0
      · rw [show ψ Q = orthConjProj Q P_def from dite_eq_left_of_eq_true (eq_true hQ)]
        have hP0v : P₀.1 v = v := (sub_eq_zero.mp (hQ : v - P₀.1 v = 0)).symm
        have heLastv : ⟪eLast, v⟫ = 0 := by
          have hadj : ⟪P₀.1 eLast, v⟫ = ⟪eLast, P₀.1 v⟫ := by
            simpa [show P₀.1.adjoint = P₀.1 from P₀.2.1] using
              (ContinuousLinearMap.adjoint_inner_right P₀.1 eLast v).symm
          rw [hP0_eLast, inner_zero_left, hP0v] at hadj; exact hadj.symm
        rw [orthConjProj_apply]
        change U (P₀.1 v + ⟪eLast, v⟫ • eLast) = u.1
        rw [hP0v, heLastv, zero_smul, add_zero, hvu]
      · rw [show ψ Q = orthConjProj Q (rankSuccProj hj2 hjn (norm_unit_orthCompl hQ)
          (hw0_proof u.1 Q)) from dite_eq_right_of_eq_false (eq_false hQ), orthConjProj_apply]
        change U ((rankSuccProj hj2 hjn _ _).1 (U.symm u.1)) = u.1
        let vOrth := fOrth u.1 Q
        let w := ‖vOrth‖⁻¹ • vOrth
        have hv_eq : v = P₀.1 v + ‖vOrth‖ • w := by
          change v = P₀.1 v + ‖fOrth u.1 Q‖ • (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)
          rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hQ).ne', one_smul]
          simp [fOrth, v, U, ContinuousLinearMap.orthCompl_apply]
        have hw1' : ‖w‖ = 1 := norm_unit_orthCompl hQ
        have hw0' : P₀.1 w = 0 := hw0_proof u.1 Q
        have hfix_v : P₀.1 v + ⟪w, v⟫ • w = v := by
          have hadj : ⟪P₀.1 w, v⟫ = ⟪w, P₀.1 v⟫ := by
            simpa [show P₀.1.adjoint = P₀.1 from P₀.2.1] using
              (ContinuousLinearMap.adjoint_inner_right P₀.1 w v).symm
          have hwP0v : ⟪w, P₀.1 v⟫ = 0 := by rw [← hadj, hw0', inner_zero_left]
          have hwv : ⟪w, v⟫ = ‖vOrth‖ := by
            conv_lhs => rw [hv_eq]
            rw [inner_add_right, hwP0v, zero_add, real_inner_smul_right,
              real_inner_self_eq_norm_sq, hw1', one_pow, mul_one]
          rw [hwv, ← hv_eq]
        change U (P₀.1 v + ⟪w, v⟫ • w) = u.1
        rw [hfix_v, hvu]
    have hμ_eq : μ = grassmannFiberMeasure n j (by omega) (by omega) u := by
      refine eq_grassmannFiberMeasure_of_stabInvariant n j (by omega) (by omega) u μ
        ((ae_map_iff hψ_meas.aemeasurable (isClosed_grassmannFiber n j u.1).measurableSet).2
          (Eventually.of_forall hμ_supp)) fun S hSu ↦ ?_
      have hS_inv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          (orthToLinearIsometryEquiv (S * Q)).symm u.1 =
            (orthToLinearIsometryEquiv Q).symm u.1 := fun Q ↦
        (orthToLinearIsometryEquiv (S * Q)).injective (by
          rw [LinearIsometryEquiv.apply_symm_apply, orthToLinearIsometryEquiv_mul_apply,
            LinearIsometryEquiv.apply_symm_apply, hSu])
      have hf_eq : ∀ Q, fOrth u.1 (S * Q) = fOrth u.1 Q := fun Q ↦ by
        dsimp [fOrth]; rw [hS_inv Q]
      have hcomm : orthConjProj S ∘ ψ = ψ ∘ (S * ·) := funext fun Q ↦ by
        dsimp only [Function.comp_apply, ψ]
        by_cases hQ : fOrth u.1 Q = 0
        · have hSQ : fOrth u.1 (S * Q) = 0 := by rw [hf_eq Q]; exact hQ
          rw [dite_eq_left_of_eq_true (eq_true hQ), dite_eq_left_of_eq_true (eq_true hSQ),
            ← orthConjProj_mul]
        · have hSQ : fOrth u.1 (S * Q) ≠ 0 := by rw [hf_eq Q]; exact hQ
          rw [dite_eq_right_of_eq_false (eq_false hQ), dite_eq_right_of_eq_false (eq_false hSQ),
            ← orthConjProj_mul]
          congr 1; apply Subtype.ext
          change P₀.1 + (innerSL ℝ (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q)).smulRight
              (‖fOrth u.1 Q‖⁻¹ • fOrth u.1 Q) =
            P₀.1 + (innerSL ℝ (‖fOrth u.1 (S * Q)‖⁻¹ • fOrth u.1 (S * Q))).smulRight
              (‖fOrth u.1 (S * Q)‖⁻¹ • fOrth u.1 (S * Q))
          rw [hf_eq Q]
      have hν_map : ν.map (S * ·) = ν := by
        ext s hs
        rw [Measure.map_apply (measurable_const_mul S) hs,
          withDensity_apply _ (hs.preimage (measurable_const_mul S)), withDensity_apply _ hs]
        have hpre : (∫⁻ Q in (S * ·) ⁻¹' s, ρ Q ∂γ) =
            ∫⁻ Q in (S * ·) ⁻¹' s, ρ (S * Q) ∂γ :=
          setLIntegral_congr_fun ((hs.preimage (measurable_const_mul S)))
            fun Q _ ↦ by dsimp [ρ, fOrth]; rw [hS_inv Q]
        rw [hpre]
        calc ∫⁻ Q in (S * ·) ⁻¹' s, ρ (S * Q) ∂γ
            = ∫⁻ Q in s, ρ Q ∂(γ.map (S * ·)) :=
              (setLIntegral_map hs hρ_meas (measurable_const_mul S)).symm
          _ = ∫⁻ Q in s, ρ Q ∂γ := by rw [map_mul_left_eq_self γ S]
      rw [Measure.map_map (measurable_orthConjProj_right S) hψ_meas, hcomm,
        ← Measure.map_map hψ_meas (measurable_const_mul S), hν_map]
    have hint_ν : ∫ P, K.projVol P ∂μ = ∫ Q, K.projVol (ψ Q) ∂ν :=
      integral_map hψ_meas.aemeasurable (continuous_projVol_right K).aestronglyMeasurable
    have hint_with : ∫ Q, K.projVol (ψ Q) ∂ν =
        ∫ Q, (c₀⁻¹ * ‖fOrth u.1 Q‖) * K.projVol (ψ Q) ∂γ := by
      have hpos_ρ : ∀ Q, 0 ≤ c₀⁻¹ * ‖fOrth u.1 Q‖ := fun Q ↦
        mul_nonneg (inv_nonneg.mpr hc0_pos.le) (norm_nonneg _)
      rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun Q ↦ ?_)
      change (ENNReal.ofReal (c₀⁻¹ * ‖fOrth u.1 Q‖)).toReal * K.projVol (ψ Q) = _
      rw [ENNReal.toReal_ofReal (hpos_ρ Q)]
    have hprod_eq : (fun Q ↦ (c₀⁻¹ * ‖fOrth u.1 Q‖) * K.projVol (ψ Q)) =
        fun Q ↦ c₀⁻¹ * sliceAvg hj2 hjn K u.1 Q := funext fun Q ↦ by
      rw [hslice_eq u.1 Q]
      by_cases hQ : fOrth u.1 Q = 0
      · rw [dite_eq_left_of_eq_true (eq_true hQ)]; simp [hQ]
      · dsimp only [ψ]
        rw [dite_eq_right_of_eq_false (eq_false hQ), dite_eq_right_of_eq_false (eq_false hQ)]
        ring
    rw [grassmannRadonToOne_def, ← hμ_eq, hint_ν, hint_with, hprod_eq, integral_const_mul,
      mul_inv_cancel_left₀ hc0_pos.ne']
  refine ⟨hint_slice, c₀, hc0_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 : sliceAvg hj2 hjn K 0 = fun _ ↦ 0 := funext fun Q ↦ by
      have hf0 : fOrth 0 Q = 0 := by simp [fOrth]
      rw [hslice_eq 0 Q, dite_eq_left_of_eq_true (eq_true hf0)]
    rw [h0, integral_zero, show meanSectionSupportFun j K 0 = 0 from by
      simp [meanSectionSupportFun], mul_zero]
  · have hpos_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hhom_avg (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
        sliceAvg hj2 hjn K x Q = ‖x‖ * sliceAvg hj2 hjn K (unitDir hx).1 Q := by
      rw [hslice_eq x Q, hslice_eq (unitDir hx).1 Q]
      have hf_eq : fOrth x Q = ‖x‖ • fOrth (unitDir hx).1 Q := by
        simp only [fOrth]
        conv_lhs => rw [← unitDir_smul_norm hx]
        rw [map_smul, map_smul]
      have hf_iff : fOrth x Q = 0 ↔ fOrth (unitDir hx).1 Q = 0 := by
        rw [hf_eq, smul_eq_zero, or_iff_right hpos_norm.ne']
      by_cases hu0 : fOrth (unitDir hx).1 Q = 0
      · rw [dite_eq_left_of_eq_true (eq_true (hf_iff.mpr hu0)),
          dite_eq_left_of_eq_true (eq_true hu0), mul_zero]
      · have hx0 : fOrth x Q ≠ 0 := fun h ↦ hu0 (hf_iff.mp h)
        rw [dite_eq_right_of_eq_false (eq_false hx0), dite_eq_right_of_eq_false (eq_false hu0)]
        have hw_eq : ‖fOrth x Q‖⁻¹ • fOrth x Q =
            ‖fOrth (unitDir hx).1 Q‖⁻¹ • fOrth (unitDir hx).1 Q := by
          rw [hf_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_norm.le, mul_inv, smul_smul]
          congr 1; field_simp [hpos_norm.ne']
        have hproj_eq : rankSuccProj hj2 hjn (norm_unit_orthCompl hx0) (hw0_proof x Q) =
            rankSuccProj hj2 hjn (norm_unit_orthCompl hu0) (hw0_proof (unitDir hx).1 Q) := by
          apply Subtype.ext
          change P₀.1 + (innerSL ℝ (‖fOrth x Q‖⁻¹ • fOrth x Q)).smulRight
              (‖fOrth x Q‖⁻¹ • fOrth x Q) =
            P₀.1 + (innerSL ℝ (‖fOrth (unitDir hx).1 Q‖⁻¹ • fOrth (unitDir hx).1 Q)).smulRight
              (‖fOrth (unitDir hx).1 Q‖⁻¹ • fOrth (unitDir hx).1 Q)
          rw [hw_eq]
        rw [hproj_eq, hf_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_norm.le, mul_assoc]
    have hint_hom : ∫ Q, sliceAvg hj2 hjn K x Q ∂γ =
        ‖x‖ * ∫ Q, sliceAvg hj2 hjn K (unitDir hx).1 Q ∂γ := by
      rw [show sliceAvg hj2 hjn K x = fun Q ↦ ‖x‖ * sliceAvg hj2 hjn K (unitDir hx).1 Q from
        funext hhom_avg, integral_const_mul]
    rw [hint_hom, hrad_sphere (unitDir hx)]
    have hcond_j : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1 := ⟨by omega, by omega, hjn⟩
    have hms_eq : meanSectionSupportFun j K x =
        ‖x‖ * grassmannRadonToOne n j (by omega) (by omega) K.projVol (unitDir hx) := by
      rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond_j),
        dite_eq_right_of_eq_false (eq_false hx)]
    rw [hms_eq]; ring

private lemma meanSectionSupportFun_add_le {n j : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    meanSectionSupportFun j K (x + y) ≤
      meanSectionSupportFun j K x + meanSectionSupportFun j K y := by
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · rcases eq_or_lt_of_le hcond.2.1 with rfl | hj2
    · rw [meanSectionSupportFun_one_eq hcond.1, meanSectionSupportFun_one_eq hcond.1,
        meanSectionSupportFun_one_eq hcond.1]
      exact (K + (-K)).innerSupportFun_add_le x y
    · obtain ⟨hint, c₀, hc0_pos, heq⟩ := sliceAvg_eq_const_mul_meanSectionSupportFun hj2 hcond.2.2 K
      have hle : ∫ Q, sliceAvg hj2 hcond.2.2 K (x + y) Q ∂orthogonalHaarProbMeasure n ≤
          (∫ Q, sliceAvg hj2 hcond.2.2 K x Q ∂orthogonalHaarProbMeasure n) +
          (∫ Q, sliceAvg hj2 hcond.2.2 K y Q ∂orthogonalHaarProbMeasure n) := by
        rw [← integral_add (hint x) (hint y)]
        refine integral_mono (hint (x + y)) ((hint x).add (hint y)) fun Q ↦ ?_
        let MQ := K.map (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap
        let vx := (orthToLinearIsometryEquiv Q).symm x
        let vy := (orthToLinearIsometryEquiv Q).symm y
        have hix := (integrable_and_integral_sliceWidth hj2 hcond.2.2 MQ vx).1
        have hiy := (integrable_and_integral_sliceWidth hj2 hcond.2.2 MQ vy).1
        have hixy := (integrable_and_integral_sliceWidth hj2 hcond.2.2 MQ (vx + vy)).1
        change ∫ z, sliceWidth hj2 hcond.2.2 MQ z ((orthToLinearIsometryEquiv Q).symm (x + y)) ≤
          (∫ z, sliceWidth hj2 hcond.2.2 MQ z vx) + (∫ z, sliceWidth hj2 hcond.2.2 MQ z vy)
        rw [map_add, ← integral_add hix hiy]
        exact integral_mono hixy (hix.add hiy) fun z ↦ sliceWidth_subadd hj2 hcond.2.2 MQ z vx vy
      rw [heq (x + y), heq x, heq y, ← mul_add] at hle
      exact le_of_mul_le_mul_left hle hc0_pos
  · simp [meanSectionSupportFun, hcond]

end MeanSectionSupportFun

/-! ### Section 2: `ConvexBody.meanSectionBody` and Structural Properties -/

section MeanSectionBody

/-- The Goodey–Weil **mean section body** $\overline{\mathrm{M}}_j K$ (`2 ≤ n`, `1 ≤ j ≤ n - 1`),
defined as the unique origin-symmetric convex body in `EuclideanSpace ℝ (Fin n)` with support
function on $S^{n-1}$ given by
$$h(\overline{\mathrm{M}}_j K, u) = (R_{j, 1} \mathrm{vol}_j(K \mid \cdot))(u)
  = \frac{n \kappa_{j - 1}}{j \kappa_{n - 1}}\, V\bigl(K[j], D_u[n - j]\bigr).$$
Out of range (`¬ (2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1)`), defaults to `0`. -/
def meanSectionBody {n : ℕ} (j : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  ofInnerSupportFun (meanSectionSupportFun j K)
    (fun x _ hc ↦ meanSectionSupportFun_smul_of_nonneg K x hc)
    (fun x y ↦ meanSectionSupportFun_add_le K x y)

/-- Definitional unfolding of the inner support function of `ConvexBody.meanSectionBody`. -/
theorem meanSectionBody_def {n : ℕ} (j : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (meanSectionBody j K).innerSupportFun = meanSectionSupportFun j K :=
  innerSupportFun_ofInnerSupportFun _ _ _

/-- Spherical support function identity for `ConvexBody.meanSectionBody`:
for `2 ≤ n`, `1 ≤ j ≤ n - 1`, and `u ∈ S^{n-1}`,
`h(meanSectionBody j K, u) = (R_{j,1} vol_j(K | ·))(u)`. -/
@[simp, grind =]
theorem innerSupportFun_meanSectionBody_eq_radon {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (meanSectionBody j K).innerSupportFun u.1 =
      grassmannRadonToOne n j hj1 (by omega) K.projVol u := by
  rw [meanSectionBody_def, meanSectionSupportFun_sphere hn hj1 hjn]

/-- Mixed-volume representation of the support function of `ConvexBody.meanSectionBody`:
for `2 ≤ n`, `1 ≤ j ≤ n - 1`, and `u ∈ S^{n-1}`,
$$h(\overline{\mathrm{M}}_j K, u)
  = \frac{n \kappa_{j - 1}}{j \kappa_{n - 1}}\, V\bigl(K[j], D_u[n - j]\bigr).$$ -/
theorem innerSupportFun_meanSectionBody_eq_const_mul_mixedVolume {n : ℕ} (hn : 2 ≤ n) (j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (meanSectionBody j K).innerSupportFun u.1 =
      ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
        mixedVolume (fun r : Fin n ↦ if r.1 < j then K else orthDisk u.1) := by
  rw [innerSupportFun_meanSectionBody_eq_radon hn j hj1 hjn K u]
  exact fiber_kubota_formula hn j hj1 hjn K u

/-- For `2 ≤ n` and `j = 1`, $\overline{\mathrm{M}}_1 K = K + (-K)$. -/
theorem meanSectionBody_one_eq_add_neg {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    meanSectionBody 1 K = K + (-K) := by
  rw [eq_iff_innerSupportFun_eq, meanSectionBody_def]
  exact funext (meanSectionSupportFun_one_eq hn K)

/-- For `2 ≤ n` and `1 ≤ j ≤ n - 1`, $\overline{\mathrm{M}}_j B = \kappa_j B$. -/
@[simp, grind =]
theorem meanSectionBody_unitBall {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    meanSectionBody j (unitBall n) = unitBallVol j • unitBall n := by
  rw [eq_iff_innerSupportFun_eq]; funext x
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 ≤ ‖x‖ := norm_nonneg x
    conv_lhs => rw [← unitDir_smul_norm hx]
    conv_rhs => rw [← unitDir_smul_norm hx]
    rw [innerSupportFun_smul_of_nonneg _ (unitDir hx).1 hpos,
      innerSupportFun_smul_of_nonneg _ (unitDir hx).1 hpos,
      innerSupportFun_meanSectionBody_eq_radon hn j hj1 hjn]
    have hproj : (unitBall n).projVol =
        fun (_ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) ↦ unitBallVol j :=
      funext fun P ↦ by rw [unitBall_def, projVol_closedBall, one_pow, mul_one]
    rw [hproj, grassmannRadonToOne_const,
      innerSupportFun_smul (unitBallVol_pos j).le, innerSupportFun_unitBall,
      mem_sphere_zero_iff_norm.mp (unitDir hx).2, mul_one]

/-- Translation invariance of `ConvexBody.meanSectionBody`:
`meanSectionBody j (x +ᵥ K) = meanSectionBody j K`. -/
@[simp, grind =]
theorem meanSectionBody_vadd {n : ℕ} (j : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    meanSectionBody j (x +ᵥ K) = meanSectionBody j K := by
  rw [eq_iff_innerSupportFun_eq, meanSectionBody_def, meanSectionBody_def]; funext y
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · by_cases hy : y = 0
    · simp [meanSectionSupportFun, hcond, hy]
    · rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
        dite_eq_right_of_eq_false (eq_false hy), meanSectionSupportFun,
        dite_eq_left_of_eq_true (eq_true hcond), dite_eq_right_of_eq_false (eq_false hy)]
      congr 2; funext P; exact projVol_vadd x K P
  · simp [meanSectionSupportFun, hcond]

/-- Positive `j`-homogeneity of `ConvexBody.meanSectionBody`:
for `2 ≤ n`, `1 ≤ j ≤ n - 1`, and `0 ≤ c`,
`meanSectionBody j (c • K) = c ^ j • meanSectionBody j K`. -/
theorem meanSectionBody_smul {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    meanSectionBody j (c • K) = c ^ j • meanSectionBody j K := by
  rw [eq_iff_innerSupportFun_eq]; funext y
  rw [meanSectionBody_def, innerSupportFun_smul (pow_nonneg hc j), meanSectionBody_def]
  have hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1 := ⟨hn, hj1, hjn⟩
  by_cases hy : y = 0
  · subst hy; simp [meanSectionSupportFun, hcond]
  · rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
      dite_eq_right_of_eq_false (eq_false hy), meanSectionSupportFun,
      dite_eq_left_of_eq_true (eq_true hcond), dite_eq_right_of_eq_false (eq_false hy)]
    have hfn : (c • K).projVol = fun P ↦ c ^ j * K.projVol P := funext fun P ↦ projVol_smul hc K P
    rw [hfn, grassmannRadonToOne_smul]; ring

/-- Inclusion monotonicity of `ConvexBody.meanSectionBody`:
`K ≤ L → meanSectionBody j K ≤ meanSectionBody j L`. -/
theorem meanSectionBody_mono {n : ℕ} (j : ℕ) {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hKL : K ≤ L) : meanSectionBody j K ≤ meanSectionBody j L := by
  rw [le_iff_forall_supportFun_le]; intro f
  let E := EuclideanSpace ℝ (Fin n)
  let x : E := (InnerProductSpace.toDual ℝ E).symm f
  have hf : f = InnerProductSpace.toDual ℝ E x :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
  rw [hf, ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
    meanSectionBody_def, meanSectionBody_def]
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · have hn1 : 1 ≤ n := by omega
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    have : Nontrivial E := inferInstance
    have : CompactSpace (projectionGrassmannian E j) :=
      isCompact_iff_compactSpace.mp (isCompact_projectionGrassmannian (E := E))
    by_cases hx : x = 0
    · rw [hx]; simp [meanSectionSupportFun, hcond]
    · rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
        dite_eq_right_of_eq_false (eq_false hx), meanSectionSupportFun,
        dite_eq_left_of_eq_true (eq_true hcond), dite_eq_right_of_eq_false (eq_false hx)]
      refine mul_le_mul_of_nonneg_left (grassmannRadonToOne_mono _ _ _ _ _ ?_ ?_ (fun P ↦
        projVol_mono hKL P)) (norm_nonneg x)
      · exact (continuous_projVol_right K).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (continuous_projVol_right L).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  · simp [meanSectionSupportFun, hcond]

/-- Reflection invariance of `ConvexBody.meanSectionBody` in the argument:
`meanSectionBody j (-K) = meanSectionBody j K`. -/
@[simp, grind =]
theorem meanSectionBody_neg {n : ℕ} (j : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    meanSectionBody j (-K) = meanSectionBody j K := by
  rw [eq_iff_innerSupportFun_eq, meanSectionBody_def, meanSectionBody_def]; funext y
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · by_cases hy : y = 0
    · simp [meanSectionSupportFun, hcond, hy]
    · rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
        dite_eq_right_of_eq_false (eq_false hy), meanSectionSupportFun,
        dite_eq_left_of_eq_true (eq_true hcond), dite_eq_right_of_eq_false (eq_false hy)]
      congr 2; funext P; exact projVol_neg K P
  · simp [meanSectionSupportFun, hcond]

/-- `ConvexBody.meanSectionBody j K` is fixed by negation:
`-(meanSectionBody j K) = meanSectionBody j K`. -/
@[simp, grind =]
theorem neg_meanSectionBody {n : ℕ} (j : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    -(meanSectionBody j K) = meanSectionBody j K := by
  rw [eq_iff_innerSupportFun_eq]; funext y; rw [innerSupportFun_neg, meanSectionBody_def]
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · by_cases hy : y = 0
    · subst hy; simp [meanSectionSupportFun, hcond]
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
        dite_eq_right_of_eq_false (eq_false hny), meanSectionSupportFun,
        dite_eq_left_of_eq_true (eq_true hcond), dite_eq_right_of_eq_false (eq_false hy)]
      have hneg_sph : unitDir hny = -unitDir hy := by
        apply Subtype.ext; change ‖-y‖⁻¹ • (-y) = -(‖y‖⁻¹ • y); simp [norm_neg, smul_neg]
      rw [hneg_sph, grassmannRadonToOne_neg, norm_neg]
  · simp [meanSectionSupportFun, hcond]

/-- For every convex body `K`, `meanSectionBody j K` is origin-symmetric. -/
theorem meanSectionBody_isOriginSymmetric {n : ℕ} (j : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : (meanSectionBody j K).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]; intro x hx
  have hneg : -x ∈ -(meanSectionBody j K) := by rw [mem_neg, neg_neg]; exact hx
  rwa [neg_meanSectionBody] at hneg

/-- $O(n)$-equivariance of `ConvexBody.meanSectionBody` under any linear isometry equivalence. -/
theorem meanSectionBody_map_linearIsometryEquiv {n : ℕ} (j : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    meanSectionBody j (K.map U.toLinearIsometry.toContinuousLinearMap) =
      (meanSectionBody j K).map U.toLinearIsometry.toContinuousLinearMap := by
  obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective n U; subst hQ
  rw [eq_iff_innerSupportFun_eq]; funext y
  have hmap_inner (M : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      (M.map (orthToLinearIsometryEquiv Q).toLinearIsometry.toContinuousLinearMap).innerSupportFun
        y = M.innerSupportFun ((orthToLinearIsometryEquiv Q).symm y) := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_map, innerSupportFun_eq_supportFun_toDual]
    congr 1; ext z
    change ⟪y, orthToLinearIsometryEquiv Q z⟫ = ⟪(orthToLinearIsometryEquiv Q).symm y, z⟫
    have hflip := (orthToLinearIsometryEquiv Q).inner_map_eq_flip z y
    rw [real_inner_comm (orthToLinearIsometryEquiv Q z) y, hflip,
      real_inner_comm ((orthToLinearIsometryEquiv Q).symm y) z]
  rw [hmap_inner, meanSectionBody_def, meanSectionBody_def]
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · by_cases hy : y = 0
    · subst hy; simp [meanSectionSupportFun, hcond]
    · have hinv : (orthToLinearIsometryEquiv Q).symm y ≠ 0 := by simp [hy]
      rw [meanSectionSupportFun, dite_eq_left_of_eq_true (eq_true hcond),
        dite_eq_right_of_eq_false (eq_false hy), meanSectionSupportFun,
        dite_eq_left_of_eq_true (eq_true hcond), dite_eq_right_of_eq_false (eq_false hinv)]
      have hact_inv : orthSphereAction Q⁻¹ (unitDir hy) = unitDir hinv := by
        apply Subtype.ext
        have hsymm : orthToLinearIsometryEquiv Q⁻¹ (‖y‖⁻¹ • y) =
            (orthToLinearIsometryEquiv Q).symm (‖y‖⁻¹ • y) := by rw [map_inv]; rfl
        change orthToLinearIsometryEquiv Q⁻¹ (‖y‖⁻¹ • y) =
          ‖(orthToLinearIsometryEquiv Q).symm y‖⁻¹ • (orthToLinearIsometryEquiv Q).symm y
        rw [hsymm, map_smul, LinearIsometryEquiv.norm_map]
      have hmap_eq : K.map (orthToLinearIsometryEquiv Q).toLinearIsometry.toContinuousLinearMap =
          K.map (orthToLinearIsometryEquiv Q).toContinuousLinearMap := rfl
      have hproj_fn : ConvexBody.projVol
          (K.map (orthToLinearIsometryEquiv Q).toLinearIsometry.toContinuousLinearMap) =
          fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j ↦
            K.projVol (orthConjProj Q⁻¹ P) := funext fun P ↦ by
        rw [hmap_eq]
        have h1 := projVol_orth Q K (orthConjProj Q⁻¹ P)
        rw [← orthConjProj_mul, mul_inv_cancel, orthConjProj_one] at h1; exact h1
      rw [hproj_fn, LinearIsometryEquiv.norm_map]; congr 1
      have hrad := grassmannRadonToOne_orthConjProj n j hcond.2.1 (by omega) Q⁻¹ (unitDir hy)
        (continuous_projVol_right K).aestronglyMeasurable
      rwa [hact_inv] at hrad
  · simp [meanSectionSupportFun, hcond]

/-- Hausdorff-metric continuity of `K ↦ meanSectionBody j K`. -/
@[continuity, fun_prop]
theorem continuous_meanSectionBody {n : ℕ} (j : ℕ) :
    Continuous (meanSectionBody (n := n) j) := by
  by_cases hcond : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 1
  · have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let c : ℝ := (n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))
    have hΦ_cont : Continuous (fun p : ConvexBody (EuclideanSpace ℝ (Fin n)) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        c * mixedVolume (fun r : Fin n ↦ if r.1 < j then p.1 else orthDisk p.2.1)) := by
      refine continuous_const.mul (continuous_mixedVolume.comp (continuous_pi fun r ↦ ?_))
      by_cases hr : r.1 < j
      · simp only [hr, ↓reduceIte]; exact continuous_fst
      · simp only [hr, ↓reduceIte]; exact continuous_orthDisk_sphere.comp continuous_snd
    let ψ : ConvexBody (EuclideanSpace ℝ (Fin n)) →
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
      ContinuousMap.curry ⟨_, hΦ_cont⟩
    have hψ_cont : Continuous ψ := ContinuousMap.continuous_of_continuous_uncurry _ hΦ_cont
    rw [Metric.continuous_iff]; intro K ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun L hLK ↦ ?_⟩
    have hψLK : dist (ψ L) (ψ K) < ε / 2 := hball hLK
    have hdiff_sph : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(meanSectionBody j L).innerSupportFun v.1 -
          (meanSectionBody j K).innerSupportFun v.1| ≤ ε / 2 := fun v ↦ by
      rw [innerSupportFun_meanSectionBody_eq_const_mul_mixedVolume
          hcond.1 j hcond.2.1 hcond.2.2 L v,
        innerSupportFun_meanSectionBody_eq_const_mul_mixedVolume
          hcond.1 j hcond.2.1 hcond.2.2 K v]
      exact (ContinuousMap.dist_apply_le_dist v).trans hψLK.le
    rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
    refine lt_of_le_of_lt (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_)
      (half_lt_self hε)
    rintro _ ⟨f, hf, rfl⟩; dsimp only
    let x : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map f]
      exact mem_closedBall_zero_iff.mp hf
    rw [show f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x from
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply f).symm,
      ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]
    by_cases hx0 : x = 0
    · rw [hx0]; simp; linarith
    · conv_lhs => rw [← unitDir_smul_norm hx0]
      rw [innerSupportFun_smul_of_nonneg _ (unitDir hx0).1 (norm_nonneg x),
        innerSupportFun_smul_of_nonneg _ (unitDir hx0).1 (norm_nonneg x), ← mul_sub, abs_mul,
        abs_of_nonneg (norm_nonneg x)]
      exact (mul_le_mul hx_norm (hdiff_sph (unitDir hx0)) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  · have hconst : meanSectionBody (n := n) j = fun _ ↦ 0 := funext fun K ↦ by
      rw [eq_iff_innerSupportFun_eq, meanSectionBody_def]; funext x
      rw [innerSupportFun_eq_supportFun_toDual, supportFun_zero]
      simp [meanSectionSupportFun, hcond]
    rw [hconst]; exact continuous_const

/-- Nonemptiness of the interior of `ConvexBody.meanSectionBody`:
if `2 ≤ n`, `1 ≤ j ≤ n - 1`, and `K` has nonempty interior, then `meanSectionBody j K` has
nonempty interior (containing `0`). -/
theorem interior_meanSectionBody_nonempty {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    (interior (meanSectionBody j K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hle : x₀ +ᵥ (r • unitBall n) ≤ K := fun z hz ↦ by
    change z ∈ (x₀ +ᵥ (r • unitBall n) : Set (EuclideanSpace ℝ (Fin n))) at hz
    rw [coe_vadd, coe_smul, coe_unitBall, Set.mem_vadd_set] at hz
    rcases hz with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine hr_sub ?_
    rw [Metric.mem_closedBall, vadd_eq_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr_pos.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hr_pos.le).trans_eq (mul_one r)
  have hmono := meanSectionBody_mono j hle
  rw [meanSectionBody_vadd, meanSectionBody_smul hn j hj1 hjn hr_pos.le,
    meanSectionBody_unitBall hn j hj1 hjn, smul_smul] at hmono
  have hc_pos : 0 < r ^ j * unitBallVol j := mul_pos (pow_pos hr_pos j) (unitBallVol_pos j)
  refine ⟨0, interior_mono hmono ?_⟩
  rw [coe_smul, interior_smul₀ hc_pos.ne']
  exact ⟨0, zero_mem_interior_unitBall n, smul_zero _⟩

end MeanSectionBody

/-! ### Section 3: Mean-Width and Lutwak-Type Identities -/

section MeanWidthAndLutwak

/-- **Mean-width identity for the Goodey–Weil mean section body**:
for `2 ≤ n`, `1 ≤ j ≤ n - 1`, and every convex body `K` in `EuclideanSpace ℝ (Fin n)`,
$$W_{n - 1}(\overline{\mathrm{M}}_j K) = \kappa_j\, W_{n - j}(K).$$ -/
theorem quermassintegralMixed_pred_meanSectionBody {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - 1) (meanSectionBody j K) =
      unitBallVol j * quermassintegralMixed (n - j) K := by
  rw [quermassintegralMixed_pred_eq_integral (by omega : 1 ≤ n)]
  have hint_eq : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (meanSectionBody j K).innerSupportFun u.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        grassmannRadonToOne n j hj1 (by omega) K.projVol u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integral_congr_ae (Eventually.of_forall fun u ↦
      innerSupportFun_meanSectionBody_eq_radon hn j hj1 hjn K u)
  rw [hint_eq, kubota_formula hn j hj1 hjn K,
    ← toSphere_integral_grassmannRadonToOne_eq_integral_grassmannianMeasure n j hj1 (by omega)
      (continuous_projVol_right K)]
  field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega),
    (unitBallVol_pos n).ne', (unitBallVol_pos j).ne']

/-- **Lutwak-type representation for the Goodey–Weil mean section body**:
for `2 ≤ n`, `1 ≤ i ≤ n`, `1 ≤ j ≤ n - 1`, and all convex bodies `K, L` in
`EuclideanSpace ℝ (Fin n)`,
$$W_{n - i}(K, \overline{\mathrm{M}}_j L)
  = \frac{\kappa_{j - 1}}{j \kappa_{n - 1}}
    \int_{S^{n-1}} V\bigl(L[j], D_u[n - j]\bigr)\, dS_{i - 1}(K, u).$$ -/
theorem mixedQuermassintegral_meanSectionBody_eq_integral {n : ℕ} (hn : 2 ≤ n) (i j : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral (n - i) K (meanSectionBody j L) =
      (unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          mixedVolume (fun r : Fin n ↦ if r.1 < j then L else orthDisk u.1)
          ∂areaMeasure (i - 1) K := by
  rw [mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hi1 hin K (meanSectionBody j L)]
  have hint_eq : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (meanSectionBody j L).innerSupportFun u.1 ∂areaMeasure (i - 1) K) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
          mixedVolume (fun r : Fin n ↦ if r.1 < j then L else orthDisk u.1)
        ∂areaMeasure (i - 1) K :=
    integral_congr_ae (Eventually.of_forall fun u ↦
      innerSupportFun_meanSectionBody_eq_const_mul_mixedVolume hn j hj1 hjn L u)
  rw [hint_eq, integral_const_mul]
  field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]

end MeanWidthAndLutwak

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses in $\mathbb{R}^3$ -/

section Witnesses

/-- Concrete $\mathbb{R}^3$ witness: $\overline{\mathrm{M}}_2 B_3 = \pi B_3$. -/
theorem meanSectionBody_two_unitBall_three :
    meanSectionBody 2 (unitBall 3) = Real.pi • unitBall 3 := by
  rw [meanSectionBody_unitBall (by decide) 2 (by decide) (by decide), unitBallVol_two]

/-- Concrete $\mathbb{R}^3$ witness: $W_2(\overline{\mathrm{M}}_2 B_3) = \frac{4}{3}\pi^2$. -/
theorem quermassintegralMixed_two_meanSectionBody_two_unitBall_three :
    quermassintegralMixed 2 (meanSectionBody 2 (unitBall 3)) = 4 / 3 * Real.pi ^ 2 := by
  rw [quermassintegralMixed_pred_meanSectionBody (by decide) 2 (by decide) (by decide),
    unitBallVol_two, quermassintegralMixed_unitBall, unitBallVol_three]; ring

end Witnesses

end ConvexBody
