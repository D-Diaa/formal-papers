module

public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.MixedVolume.OrthogonalDisk

/-!
# Kubota's Formula and the Fiber Kubota Projection Formula

This module proves Kubota's quermassintegral projection formula and the fiber Kubota mixed-volume
projection formula in `EuclideanSpace ℝ (Fin n)`:

1. **Kubota's formula (`ConvexBody.kubota_formula`)**:
   for `2 ≤ n`, `1 ≤ j ≤ n - 1`, and every convex body `K`,
   $$W_{n - j}(K) = \frac{\kappa_n}{\kappa_j} \int_{\mathrm{Gr}_{j, n}} \mathrm{vol}_j(K \mid E)\,
   d\nu_{j, n}(E).$$
2. **Fiber Kubota formula (`ConvexBody.fiber_kubota_formula`)**:
   for `2 ≤ n`, `1 ≤ j ≤ n - 1`, every convex body `K`, and every unit direction `u ∈ S^{n-1}`,
   $$(R_{j, 1} \mathrm{vol}_j(K \mid \cdot))(u)
     = \frac{n \kappa_{j - 1}}{j \kappa_{n - 1}}\, V\bigl(K[j], D_u[n - j]\bigr).$$
3. **Concrete `[Nontrivial]` witnesses in $\mathbb{R}^3$**:
   `ConvexBody.kubota_formula_unitBall_three_two` and
   `ConvexBody.fiber_kubota_formula_unitBall_three_two`.

## Main declarations

- `ConvexBody.kubota_formula`, `ConvexBody.fiber_kubota_formula`.
- `ConvexBody.kubota_formula_unitBall_three_two`,
  `ConvexBody.fiber_kubota_formula_unitBall_three_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 2: Kubota's Formula and Fiber Kubota Formula -/

section KubotaFormulas

private lemma starProjection_span_singleton {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (ℝ ∙ x).starProjection = (innerSL ℝ x).smulRight x := by
  ext y
  have hproj : (ℝ ∙ x).starProjection y = ⟪x, y⟫ • x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_span_singleton.mpr ⟨⟪x, y⟫, rfl⟩) fun z hz ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx, one_pow, mul_one, real_inner_comm y x]; ring
  rw [hproj]; simp

/-- Codimension-`1` case of Kubota's formula (`2 ≤ n`, `j = n - 1`):
`W_1(K) = (κ_n / κ_{n - 1}) * ∫ P, K.projVol P ∂grassmannianMeasure n (n - 1)`. -/
private lemma kubota_formula_pred {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed 1 K =
      (unitBallVol n / unitBallVol (n - 1)) *
        ∫ P, K.projVol P ∂grassmannianMeasure n (n - 1) (by omega) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nontrivial E := inferInstance
  let C : Fin (n - 1) → ConvexBody E := fun _ ↦ K
  have hcons_eq (L : ConvexBody E) :
      mixedVolume (consBody L C) =
        mixedVolume (fun r : Fin n ↦ if r.1 < n - 1 then K else L) := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← mixedVolume_comp_perm (consBody L C) (Equiv.swap ⟨0, hn1⟩ last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : r = last
    · subst hr; rw [Equiv.swap_apply_right, consBody_zero hn1]; simp [last]
    · have hlt : r.1 < n - 1 := by
        have : r.1 ≠ n - 1 := fun h ↦ hr (Fin.ext h); omega
      by_cases hr0 : r = ⟨0, hn1⟩
      · subst hr0
        have hlast0 : last.1 ≠ 0 := by dsimp [last]; omega
        rw [Equiv.swap_apply_left]; simp [hlt, consBody_def, hlast0, C]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr]
        have hr0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        simp [hlt, consBody_def, hr0', C]
  have hW1 : quermassintegralMixed 1 K = mixedVolume (consBody (unitBall n) C) := by
    rw [hcons_eq, quermassintegralMixed_def]; congr 1; funext r
    simp [show (r.1 + 1 < n ↔ r.1 < n - 1) by omega]
  let σ := (volume : Measure E).toSphere
  let μ := mixedAreaMeasure C
  have hFub : ∫ v : Metric.sphere (0 : E) 1,
        (∫ w : Metric.sphere (0 : E) 1, |⟪(v : E), (w : E)⟫| ∂μ) ∂σ =
      ∫ w : Metric.sphere (0 : E) 1,
        (∫ v : Metric.sphere (0 : E) 1, |⟪(v : E), (w : E)⟫| ∂σ) ∂μ := by
    let F : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 → ℝ :=
      fun p ↦ |⟪(p.1 : E), (p.2 : E)⟫|
    have hF_cont : Continuous F :=
      continuous_abs.comp ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd))
    exact integral_integral_swap
      (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))
  have hRHS_fub : ∫ w : Metric.sphere (0 : E) 1,
        (∫ v : Metric.sphere (0 : E) 1, |⟪(v : E), (w : E)⟫| ∂σ) ∂μ =
      2 * unitBallVol (n - 1) * ((n : ℝ) * quermassintegralMixed 1 K) := by
    have hinner : ∀ w : Metric.sphere (0 : E) 1,
        (∫ v : Metric.sphere (0 : E) 1, |⟪(v : E), (w : E)⟫| ∂σ) =
          2 * unitBallVol (n - 1) * (unitBall n).innerSupportFun (w : E) := fun w ↦ by
      rw [integral_abs_inner_toSphere (w : E), innerSupportFun_unitBall]
    simp_rw [hinner, integral_const_mul]
    have hmv := mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1 (unitBall n) C
    rw [← hW1] at hmv
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hint_eq : ∫ w : Metric.sphere (0 : E) 1, (unitBall n).innerSupportFun (w : E) ∂μ =
        (n : ℝ) * quermassintegralMixed 1 K := by
      rw [hmv, mul_inv_cancel_left₀ hn0]
    rw [hint_eq]
  have hLHS_fub : ∫ v : Metric.sphere (0 : E) 1,
        (∫ w : Metric.sphere (0 : E) 1, |⟪(v : E), (w : E)⟫| ∂μ) ∂σ =
      2 * ((n : ℝ) * unitBallVol n) *
        ∫ P, K.projVol P ∂grassmannianMeasure n (n - 1) (by omega) := by
    let orthMap : Metric.sphere (0 : E) 1 → projectionGrassmannian E (n - 1) :=
      fun v ↦ orthHyperplaneProj (mem_sphere_zero_iff_norm.mp v.2)
    have horth_cont : Continuous orthMap := by
      refine continuous_induced_rng.2 ?_
      change Continuous fun v : Metric.sphere (0 : E) 1 ↦ (orthMap v).1
      have hfn : (fun v : Metric.sphere (0 : E) 1 ↦ (orthMap v).1) =
          fun v : Metric.sphere (0 : E) 1 ↦
            ContinuousLinearMap.id ℝ E - (innerSL ℝ (v : E)).smulRight (v : E) :=
        funext fun v ↦ by
          change (ℝ ∙ (v : E))ᗮ.starProjection = _
          rw [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_def,
            starProjection_span_singleton (mem_sphere_zero_iff_norm.mp v.2)]
      rw [hfn]
      exact continuous_const.sub (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
        ((innerSL ℝ (E := E)).continuous.comp continuous_subtype_val)).clm_apply
          continuous_subtype_val)
    have hmap_unif :
        (TauCeti.Probability.uniformSphereMeasure E).map orthMap =
          grassmannianMeasure n (n - 1) (by omega) := by
      have : IsProbabilityMeasure ((TauCeti.Probability.uniformSphereMeasure E).map orthMap) :=
        (Measure.isProbabilityMeasure_map_iff horth_cont.measurable.aemeasurable).2 inferInstance
      refine eq_grassmannianMeasure_of_orthInvariant n (n - 1) (by omega) _ fun Q ↦ ?_
      rw [Measure.map_map (measurable_orthConjProj_right Q) horth_cont.measurable]
      have hcomm : orthConjProj Q ∘ orthMap = orthMap ∘ orthSphereAction Q := funext fun v ↦ by
        apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
        let U := orthToLinearIsometryEquiv Q
        change U ((orthMap v).1 (U.symm x)) = (orthMap (orthSphereAction Q v)).1 x
        have happ (u : Metric.sphere (0 : E) 1) (y : E) :
            (orthMap u).1 y = y - ⟪(u : E), y⟫ • (u : E) := by
          change (ℝ ∙ (u : E))ᗮ.starProjection y = _
          rw [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
            starProjection_span_singleton (mem_sphere_zero_iff_norm.mp u.2)]; simp
        rw [happ v (U.symm x), happ (orthSphereAction Q v) x, map_sub, map_smul,
          U.apply_symm_apply, coe_orthSphereAction, ← U.inner_map_map (v : E) (U.symm x),
          U.apply_symm_apply]
      have hmeasQ : Measurable (orthSphereAction Q) :=
        (((orthToLinearIsometryEquiv Q).continuous.comp
          continuous_subtype_val).subtype_mk _).measurable
      have hmapQ : (TauCeti.Probability.uniformSphereMeasure E).map (orthSphereAction Q) =
          TauCeti.Probability.uniformSphereMeasure E :=
        (orthToLinearIsometryEquiv Q).map_uniformSphereMeasure
      rw [hcomm, ← Measure.map_map horth_cont.measurable hmeasQ, hmapQ]
    have hinner_v (v : Metric.sphere (0 : E) 1) :
        (∫ w : Metric.sphere (0 : E) 1, |⟪(v : E), (w : E)⟫| ∂μ) =
          2 * K.projVol (orthMap v) := by
      have hv_norm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      have hcauchy := cauchy_projection_formula K hv_norm (orthHyperplaneProj_apply_self hv_norm)
      rw [← hcons_eq (symmSegment (v : E)),
        mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))] at hcauchy
      simpa only [innerSupportFun_symmSegment] using hcauchy
    simp_rw [hinner_v, integral_const_mul]
    have hunif_int : ∫ v : Metric.sphere (0 : E) 1, K.projVol (orthMap v)
          ∂TauCeti.Probability.uniformSphereMeasure E =
        ∫ P, K.projVol P ∂grassmannianMeasure n (n - 1) (by omega) := by
      rw [← hmap_unif, integral_map horth_cont.measurable.aemeasurable
        (continuous_projVol_right K).aestronglyMeasurable]
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, ← Measure.real, toSphere_volume_real_univ n] at hunif_int
    have harea_pos : 0 < (n : ℝ) * unitBallVol n :=
      mul_pos (Nat.cast_pos.mpr hn1) (unitBallVol_pos n)
    have hσ_int : ∫ v : Metric.sphere (0 : E) 1, K.projVol (orthMap v) ∂σ =
        ((n : ℝ) * unitBallVol n) *
          ∫ P, K.projVol P ∂grassmannianMeasure n (n - 1) (by omega) := by
      rw [← hunif_int, mul_inv_cancel_left₀ harea_pos.ne']
    rw [hσ_int]; ring
  rw [hLHS_fub, hRHS_fub] at hFub
  have hpos1 : (0 : ℝ) < unitBallVol (n - 1) := unitBallVol_pos (n - 1)
  have hposn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  field_simp [hpos1.ne', hposn.ne'] at hFub ⊢
  linarith

/-- Codimension-`1` case of the fiber Kubota formula (`2 ≤ n`, `j = n - 1`). -/
private lemma fiber_kubota_formula_pred {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n (n - 1) (by omega) (by omega) K.projVol u =
      ((n : ℝ) * unitBallVol (n - 2) / (((n - 1 : ℕ) : ℝ) * unitBallVol (n - 1))) *
        mixedVolume (fun r : Fin n ↦ if r.1 < n - 1 then K else orthDisk u.1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E' := inferInstance
  have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  let W : Submodule ℝ E := (ℝ ∙ (u : E))ᗮ
  have hfinW : Module.finrank ℝ W = n - 1 := by
    have hv0 : (u : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
    have hsum : Module.finrank ℝ (ℝ ∙ (u : E)) + Module.finrank ℝ W = Module.finrank ℝ E :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hv0] at hsum; omega
  let eW : E' ≃ₗᵢ[ℝ] W :=
    (EuclideanSpace.basisFun (Fin (n - 1)) ℝ).equiv
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hfinW)) (Equiv.refl _)
  let emb : E' →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
  let orthMap : Metric.sphere (0 : E') 1 → projectionGrassmannian E (n - 1) :=
    fun v' ↦ orthHyperplaneProj (by rw [emb.norm_map, mem_sphere_zero_iff_norm.mp v'.2])
  have happ (v' : Metric.sphere (0 : E') 1) (x : E) :
      (orthMap v').1 x = x - ⟪emb v'.1, x⟫ • emb v'.1 := by
    change (ℝ ∙ emb v'.1)ᗮ.starProjection x = _
    rw [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
      starProjection_span_singleton (by rw [emb.norm_map, mem_sphere_zero_iff_norm.mp v'.2])]
    simp
  have horth_cont : Continuous orthMap := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun v' : Metric.sphere (0 : E') 1 ↦ (orthMap v').1
    have hfn : (fun v' : Metric.sphere (0 : E') 1 ↦ (orthMap v').1) =
        fun v' : Metric.sphere (0 : E') 1 ↦
          ContinuousLinearMap.id ℝ E - (innerSL ℝ (emb v'.1)).smulRight (emb v'.1) :=
      funext fun v' ↦ ContinuousLinearMap.ext fun x ↦ by rw [happ v' x, sub_apply]; simp
    rw [hfn]
    have hemb : Continuous fun v' : Metric.sphere (0 : E') 1 ↦ emb v'.1 :=
      emb.continuous.comp continuous_subtype_val
    exact continuous_const.sub (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
      ((innerSL ℝ (E := E)).continuous.comp hemb)).clm_apply hemb)
  have hmem_fib (v' : Metric.sphere (0 : E') 1) : orthMap v' ∈ grassmannFiber n (n - 1) u.1 := by
    rw [mem_grassmannFiber_iff, happ v' u.1]
    have hu_orth : ⟪emb v'.1, u.1⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (eW v'.1).2
    rw [hu_orth, zero_smul, sub_zero]
  have hmap_unif : (TauCeti.Probability.uniformSphereMeasure E').map orthMap =
      grassmannFiberMeasure n (n - 1) (by omega) (by omega) u := by
    have : IsProbabilityMeasure ((TauCeti.Probability.uniformSphereMeasure E').map orthMap) :=
      (Measure.isProbabilityMeasure_map_iff horth_cont.measurable.aemeasurable).2 inferInstance
    refine eq_grassmannFiberMeasure_of_stabInvariant n (n - 1) (by omega) (by omega) u _ ?_ ?_
    · exact (ae_map_iff horth_cont.measurable.aemeasurable
        (isClosed_grassmannFiber n (n - 1) u.1).measurableSet).2 (Eventually.of_forall hmem_fib)
    · intro Q hQu
      let U := orthToLinearIsometryEquiv Q
      have hUW (y : W) : U y.1 ∈ W := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← hQu, U.inner_map_map]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      have hUinvW (y : W) : U.symm y.1 ∈ W := by
        have hQu' : U.symm u.1 = u.1 := U.injective (by rw [U.apply_symm_apply, hQu])
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← hQu', U.symm.inner_map_map]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      let UW : W ≃ₗᵢ[ℝ] W :=
        { toFun := fun y ↦ ⟨U y.1, hUW y⟩, invFun := fun y ↦ ⟨U.symm y.1, hUinvW y⟩
          left_inv := fun y ↦ Subtype.ext (U.symm_apply_apply y.1)
          right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1)
          map_add' := fun _ _ ↦ Subtype.ext (map_add U _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul U _ _)
          norm_map' := fun y ↦ U.norm_map y.1 }
      let V' : E' ≃ₗᵢ[ℝ] E' := eW.trans (UW.trans eW.symm)
      let act' : Metric.sphere (0 : E') 1 → Metric.sphere (0 : E') 1 :=
        fun v' ↦ ⟨V' v'.1, by rw [mem_sphere_zero_iff_norm, V'.norm_map,
          mem_sphere_zero_iff_norm.mp v'.2]⟩
      have hemb_V' (v' : E') : emb (V' v') = U (emb v') := by
        change (eW (eW.symm (UW (eW v'))) : E) = U (eW v').1
        rw [eW.apply_symm_apply]; rfl
      have hcomm : orthConjProj Q ∘ orthMap = orthMap ∘ act' := funext fun v' ↦ by
        apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
        change U ((orthMap v').1 (U.symm x)) = (orthMap (act' v')).1 x
        rw [happ v' (U.symm x), happ (act' v') x, map_sub, map_smul, U.apply_symm_apply]
        change x - ⟪emb v'.1, U.symm x⟫ • U (emb v'.1) =
          x - ⟪emb (V' v'.1), x⟫ • emb (V' v'.1)
        rw [hemb_V', ← U.inner_map_map (emb v'.1) (U.symm x), U.apply_symm_apply]
      have hmeas_act' : Measurable act' :=
        ((V'.continuous.comp continuous_subtype_val).subtype_mk _).measurable
      have hmapV' : (TauCeti.Probability.uniformSphereMeasure E').map act' =
          TauCeti.Probability.uniformSphereMeasure E' := V'.map_uniformSphereMeasure
      rw [Measure.map_map (measurable_orthConjProj_right Q) horth_cont.measurable,
        hcomm, ← Measure.map_map horth_cont.measurable hmeas_act', hmapV']
  let C : Fin (n - 1) → ConvexBody E := fun _ ↦ K
  have hcons_eq (L : ConvexBody E) :
      mixedVolume (consBody L C) =
        mixedVolume (fun r : Fin n ↦ if r.1 < n - 1 then K else L) := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← mixedVolume_comp_perm (consBody L C) (Equiv.swap ⟨0, hn1⟩ last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : r = last
    · subst hr; rw [Equiv.swap_apply_right, consBody_zero hn1]; simp [last]
    · have hlt : r.1 < n - 1 := by
        have : r.1 ≠ n - 1 := fun h ↦ hr (Fin.ext h); omega
      by_cases hr0 : r = ⟨0, hn1⟩
      · subst hr0
        have hlast0 : last.1 ≠ 0 := by dsimp [last]; omega
        rw [Equiv.swap_apply_left]; simp [hlt, consBody_def, hlast0, C]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr]
        have hr0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        simp [hlt, consBody_def, hr0', C]
  let σ' := (volume : Measure E').toSphere
  let μ := mixedAreaMeasure C
  have hFub : ∫ v' : Metric.sphere (0 : E') 1,
        (∫ w : Metric.sphere (0 : E) 1, |⟪emb v'.1, (w : E)⟫| ∂μ) ∂σ' =
      ∫ w : Metric.sphere (0 : E) 1,
        (∫ v' : Metric.sphere (0 : E') 1, |⟪emb v'.1, (w : E)⟫| ∂σ') ∂μ := by
    let F : Metric.sphere (0 : E') 1 × Metric.sphere (0 : E) 1 → ℝ :=
      fun p ↦ |⟪emb p.1.1, (p.2 : E)⟫|
    have hF_cont : Continuous F :=
      continuous_abs.comp ((emb.continuous.comp (continuous_subtype_val.comp continuous_fst)).inner
        (continuous_subtype_val.comp continuous_snd))
    exact integral_integral_swap
      (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))
  have hRHS_fub : ∫ w : Metric.sphere (0 : E) 1,
        (∫ v' : Metric.sphere (0 : E') 1, |⟪emb v'.1, (w : E)⟫| ∂σ') ∂μ =
      2 * unitBallVol (n - 2) *
        ((n : ℝ) * mixedVolume (fun r : Fin n ↦ if r.1 < n - 1 then K else orthDisk u.1)) := by
    have hinner (w : Metric.sphere (0 : E) 1) :
        (∫ v' : Metric.sphere (0 : E') 1, |⟪emb v'.1, (w : E)⟫| ∂σ') =
          2 * unitBallVol (n - 2) * (orthDisk u.1).innerSupportFun (w : E) := by
      let wW : W := ⟨(w : E) - ⟪(u : E), (w : E)⟫ • (u : E), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring⟩
      have hdot (v' : Metric.sphere (0 : E') 1) :
          ⟪emb v'.1, (w : E)⟫ = ⟪v'.1, eW.symm wW⟫ := by
        have hv_orth : ⟪emb v'.1, (u : E)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (eW v'.1).2
        have h1 : ⟪emb v'.1, (w : E)⟫ = ⟪(eW v'.1 : W), wW⟫ := by
          change ⟪emb v'.1, (w : E)⟫ = ⟪emb v'.1, (w : E) - ⟪(u : E), (w : E)⟫ • (u : E)⟫
          rw [inner_sub_right, real_inner_smul_right, hv_orth, mul_zero, sub_zero]
        rw [h1, ← eW.symm.inner_map_map (eW v'.1) wW, eW.symm_apply_apply]
      have hwW_norm : ‖wW‖ = (orthDisk u.1).innerSupportFun (w : E) := by
        rw [innerSupportFun_orthDisk hu_norm]; rfl
      simp_rw [hdot]
      rw [integral_abs_inner_toSphere (eW.symm wW), show n - 1 - 1 = n - 2 by omega,
        eW.symm.norm_map, hwW_norm]
    simp_rw [hinner, integral_const_mul]
    have hmv := mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1 (orthDisk u.1) C
    rw [hcons_eq] at hmv
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hint_eq : ∫ w : Metric.sphere (0 : E) 1, (orthDisk u.1).innerSupportFun (w : E) ∂μ =
        (n : ℝ) * mixedVolume (fun r : Fin n ↦ if r.1 < n - 1 then K else orthDisk u.1) := by
      rw [hmv, mul_inv_cancel_left₀ hn0]
    rw [hint_eq]
  have hLHS_fub : ∫ v' : Metric.sphere (0 : E') 1,
        (∫ w : Metric.sphere (0 : E) 1, |⟪emb v'.1, (w : E)⟫| ∂μ) ∂σ' =
      2 * (((n - 1 : ℕ) : ℝ) * unitBallVol (n - 1)) *
        grassmannRadonToOne n (n - 1) (by omega) (by omega) K.projVol u := by
    have hinner_v (v' : Metric.sphere (0 : E') 1) :
        (∫ w : Metric.sphere (0 : E) 1, |⟪emb v'.1, (w : E)⟫| ∂μ) =
          2 * K.projVol (orthMap v') := by
      have hv_norm : ‖emb v'.1‖ = 1 := by rw [emb.norm_map, mem_sphere_zero_iff_norm.mp v'.2]
      have hcauchy := cauchy_projection_formula K hv_norm (orthHyperplaneProj_apply_self hv_norm)
      rw [← hcons_eq (symmSegment (emb v'.1)),
        mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))] at hcauchy
      simpa only [innerSupportFun_symmSegment] using hcauchy
    simp_rw [hinner_v, integral_const_mul]
    have hunif_int : ∫ v' : Metric.sphere (0 : E') 1, K.projVol (orthMap v')
          ∂TauCeti.Probability.uniformSphereMeasure E' =
        grassmannRadonToOne n (n - 1) (by omega) (by omega) K.projVol u := by
      rw [grassmannRadonToOne_def, ← hmap_unif, integral_map horth_cont.measurable.aemeasurable
        (continuous_projVol_right K).aestronglyMeasurable]
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, ← Measure.real, toSphere_volume_real_univ (n - 1)] at hunif_int
    have harea_pos : 0 < ((n - 1 : ℕ) : ℝ) * unitBallVol (n - 1) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (unitBallVol_pos (n - 1))
    have hσ_int : ∫ v' : Metric.sphere (0 : E') 1, K.projVol (orthMap v') ∂σ' =
        (((n - 1 : ℕ) : ℝ) * unitBallVol (n - 1)) *
          grassmannRadonToOne n (n - 1) (by omega) (by omega) K.projVol u := by
      rw [← hunif_int, mul_inv_cancel_left₀ harea_pos.ne']
    rw [hσ_int]; ring
  rw [hLHS_fub, hRHS_fub] at hFub
  have hpos1 : (0 : ℝ) < unitBallVol (n - 1) := unitBallVol_pos (n - 1)
  have hposn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hpos1.ne', hposn1.ne'] at hFub ⊢
  linarith

/-- Right derivative at `0` of `V((K + max t 0 • L)[j], C)` (`j ≤ n`). -/
private lemma hasDerivWithinAt_mixedVolume_prefix {n : ℕ} (j : ℕ) (hjn : j ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    HasDerivWithinAt
      (fun t : ℝ ↦ mixedVolume
        (fun r : Fin n ↦ if r.1 < j then K + max t 0 • L else C r))
      (∑ i ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < j),
        mixedVolume (Function.update (fun r : Fin n ↦ if r.1 < j then K else C r) i L))
      (Set.Ici 0) 0 := by
  induction j generalizing C with
  | zero =>
    have hempty : Finset.univ.filter (fun r : Fin n ↦ r.1 < 0) = ∅ := by ext r; simp
    rw [hempty, Finset.sum_empty]
    simpa using (hasDerivAt_const (0 : ℝ) (mixedVolume C)).hasDerivWithinAt
  | succ m ih =>
    have hmn : m ≤ n := by omega
    let idx : Fin n := ⟨m, by omega⟩
    have hsplit (t : ℝ) :
        mixedVolume (fun r : Fin n ↦ if r.1 < m + 1 then K + max t 0 • L else C r) =
          mixedVolume
              (fun r : Fin n ↦ if r.1 < m then K + max t 0 • L else Function.update C idx K r) +
            max t 0 * mixedVolume
              (fun r : Fin n ↦ if r.1 < m then K + max t 0 • L else Function.update C idx L r) := by
      have hupd : (fun r : Fin n ↦ if r.1 < m + 1 then K + max t 0 • L else C r) =
          Function.update (fun r : Fin n ↦ if r.1 < m then K + max t 0 • L else C r)
            idx (K + max t 0 • L) := by
        funext r; by_cases hr : r = idx
        · subst hr; simp [idx]
        · rw [Function.update_of_ne hr]
          have hne : r.1 ≠ m := fun h ↦ hr (Fin.ext h)
          simp [show (r.1 < m + 1 ↔ r.1 < m) by omega]
      have hupdX (X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Function.update (fun r : Fin n ↦ if r.1 < m then K + max t 0 • L else C r) idx X =
            fun r : Fin n ↦ if r.1 < m then K + max t 0 • L else Function.update C idx X r := by
        funext r; by_cases hr : r = idx
        · subst hr; simp [idx]
        · rw [Function.update_of_ne hr, Function.update_of_ne hr]
      rw [hupd, mixedVolume_update_add, mixedVolume_update_smul _ _ (le_max_right t 0) L,
        hupdX K, hupdX L]
    simp_rw [hsplit]
    have hd1 := ih hmn (Function.update C idx K)
    have hd_max : HasDerivWithinAt (fun t : ℝ ↦ max t 0) 1 (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
        (fun t ht ↦ max_eq_left ht) (max_eq_left le_rfl)
    have hd2_raw := hd_max.mul (ih hmn (Function.update C idx L))
    simp only [max_self, zero_mul, one_mul, add_zero] at hd2_raw
    have hd_sum := hd1.add hd2_raw
    have hK0 : K + (0 : ℝ) • L = K := by
      have h0L : (0 : ℝ) • L = (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) :=
        SetLike.coe_injective (by rw [coe_smul, Set.zero_smul_set L.nonempty, coe_zero])
      rw [h0L, add_zero]
    rw [hK0] at hd_sum
    refine hd_sum.congr_deriv ?_
    have hfilt : Finset.univ.filter (fun r : Fin n ↦ r.1 < m + 1) =
        insert idx (Finset.univ.filter (fun r : Fin n ↦ r.1 < m)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with h1 | h1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr h1,
        fun h ↦ h.elim (fun hr ↦ by subst hr; simp [idx]) (fun hr ↦ by omega)⟩
    have hnmem : idx ∉ Finset.univ.filter (fun r : Fin n ↦ r.1 < m) := by simp [idx]
    have hs_eq : (∑ i ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m),
          mixedVolume
            (Function.update (fun r : Fin n ↦ if r.1 < m then K else Function.update C idx K r)
              i L)) =
        ∑ i ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m),
          mixedVolume (Function.update (fun r : Fin n ↦ if r.1 < m + 1 then K else C r) i L) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i.1 < m := (Finset.mem_filter.mp hi).2
      congr 1; funext r
      by_cases hri : r = i
      · subst hri; simp
      · rw [Function.update_of_ne hri, Function.update_of_ne hri]
        by_cases hr_idx : r = idx
        · subst hr_idx; simp [idx]
        · rw [Function.update_of_ne hr_idx]
          have hne : r.1 ≠ m := fun h ↦ hr_idx (Fin.ext h)
          simp [show (r.1 < m ↔ r.1 < m + 1) by omega]
    have he_eq : mixedVolume (fun r : Fin n ↦ if r.1 < m then K else Function.update C idx L r) =
        mixedVolume (Function.update (fun r : Fin n ↦ if r.1 < m + 1 then K else C r) idx L) := by
      congr 1; funext r
      by_cases hr : r = idx
      · subst hr; simp [idx]
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]
        have hne : r.1 ≠ m := fun h ↦ hr (Fin.ext h)
        by_cases hlt : r.1 < m
        · simp [hlt, show r.1 < m + 1 by omega]
        · have hnot : ¬ (r.1 < m + 1) := by omega
          simp [hlt, hnot]
    rw [hs_eq, he_eq, hfilt, Finset.sum_insert hnmem, add_comm]

/-- Right derivative at `0` of `V((K + max t 0 • L)[j], L[n - j])` (`1 ≤ j ≤ n`) equals
`j * V(K[j - 1], L[n - (j - 1)])`. -/
private lemma hasDerivWithinAt_mixedVolume_prefix_const {n : ℕ} (j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    HasDerivWithinAt
      (fun t : ℝ ↦ mixedVolume (fun r : Fin n ↦ if r.1 < j then K + max t 0 • L else L))
      ((j : ℝ) * mixedVolume (fun r : Fin n ↦ if r.1 < j - 1 then K else L))
      (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_mixedVolume_prefix j hjn K L (fun _ ↦ L)).congr_deriv ?_
  have hterm : ∀ i ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < j),
      mixedVolume (Function.update (fun r : Fin n ↦ if r.1 < j then K else L) i L) =
        mixedVolume (fun r : Fin n ↦ if r.1 < j - 1 then K else L) := fun i hi ↦ by
    have hi_lt : i.1 < j := (Finset.mem_filter.mp hi).2
    let last : Fin n := ⟨j - 1, by omega⟩
    rw [← mixedVolume_comp_perm _ (Equiv.swap i last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr_l : r = last
    · subst hr_l; rw [Equiv.swap_apply_right, Function.update_self]; simp [last]
    · by_cases hr_i : r = i
      · subst hr_i; rw [Equiv.swap_apply_left, Function.update_of_ne (Ne.symm hr_l)]
        have hlt_r : r.1 < j - 1 := by
          have : r.1 ≠ j - 1 := fun h ↦ hr_l (Fin.ext h); omega
        simp [last, hlt_r, show j - 1 < j by omega]
      · rw [Equiv.swap_apply_of_ne_of_ne hr_i hr_l, Function.update_of_ne hr_i]
        have hne : r.1 ≠ j - 1 := fun h ↦ hr_l (Fin.ext h)
        simp [show (r.1 < j ↔ r.1 < j - 1) by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hbij : (Finset.univ.filter (fun r : Fin n ↦ r.1 < j)).card =
      (Finset.univ : Finset (Fin j)).card :=
    Finset.card_bij (fun r hr ↦ (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Isometric coordinate embedding `ℝ^j →ₗᵢ[ℝ] ℝ^n` into the first `j` coordinates (`j ≤ n`). -/
private def coordEmbed {n j : ℕ} (hjn : j ≤ n) :
    EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 < j then y.ofLp ⟨i.1, hi⟩ else 0
  map_add' _ _ := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    by_cases hi : i.1 < j <;> simp [hi]
  map_smul' _ _ := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    by_cases hi : i.1 < j <;> simp [hi]
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    change ∑ i : Fin n, ‖if hi : i.1 < j then y.ofLp ⟨i.1, hi⟩ else (0 : ℝ)‖ ^ 2 =
      ∑ m : Fin j, ‖y.ofLp m‖ ^ 2
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < j),
        ‖if hi : i.1 < j then y.ofLp ⟨i.1, hi⟩ else (0 : ℝ)‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < j), hzero,
      add_zero]
    symm
    exact Finset.sum_nbij (fun m : Fin j ↦ (⟨m.1, by omega⟩ : Fin n))
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun m _ ↦ by simp [m.2])

private lemma coordEmbed_apply_ofLp {n j : ℕ} (hjn : j ≤ n)
    (y : EuclideanSpace ℝ (Fin j)) (i : Fin n) :
    (coordEmbed hjn y).ofLp i = if hi : i.1 < j then y.ofLp ⟨i.1, hi⟩ else 0 := rfl

private lemma coordEmbed_adjoint_apply {n j : ℕ} (hjn : j ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (m : Fin j) :
    ((coordEmbed hjn).toContinuousLinearMap.adjoint x).ofLp m = x.ofLp ⟨m.1, by omega⟩ := by
  have hinner : ⟪(coordEmbed hjn).toContinuousLinearMap.adjoint x,
      EuclideanSpace.single m (1 : ℝ)⟫ =
      ⟪x, coordEmbed hjn (EuclideanSpace.single m (1 : ℝ))⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [EuclideanSpace.inner_single_right] at hinner
  simp only [starRingEnd_apply, star_trivial, one_mul] at hinner; rw [hinner]
  have hsingle : coordEmbed hjn (EuclideanSpace.single m (1 : ℝ)) =
      EuclideanSpace.single (⟨m.1, by omega⟩ : Fin n) (1 : ℝ) :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ by
      rw [coordEmbed_apply_ofLp]; simp only [EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
      by_cases hi : i.1 < j
      · have hiff : (⟨i.1, hi⟩ : Fin j) = m ↔ i = ⟨m.1, by omega⟩ := by simp [Fin.ext_iff]
        by_cases h : i = ⟨m.1, by omega⟩ <;> simp [hi, h, mt hiff.mp]
      · simp [hi, show i ≠ ⟨m.1, by omega⟩ from fun h ↦ hi (by simp [h, m.2])]
  rw [hsingle, EuclideanSpace.inner_single_right]; simp

private lemma coordEmbed_adjoint_comp {n j : ℕ} (hjn : j ≤ n) :
    (coordEmbed hjn).toContinuousLinearMap.adjoint.comp (coordEmbed hjn).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin j)) :=
  ContinuousLinearMap.ext fun y ↦ WithLp.ofLp_injective 2 <| funext fun m ↦ by
    change ((coordEmbed hjn).toContinuousLinearMap.adjoint (coordEmbed hjn y)).ofLp m = y.ofLp m
    rw [coordEmbed_adjoint_apply, coordEmbed_apply_ofLp]; simp [m.2]

private lemma coordEmbed_comp_adjoint {n j : ℕ} (hjn : j ≤ n) :
    (coordEmbed hjn).toContinuousLinearMap.comp (coordEmbed hjn).toContinuousLinearMap.adjoint =
      (stdCoordProj n j hjn).1 :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change (coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint x)).ofLp i = _
    rw [coordEmbed_apply_ofLp, stdCoordProj_apply_ofLp]
    by_cases hi : i.1 < j
    · simp only [hi, ↓reduceDIte, ↓reduceIte]; exact coordEmbed_adjoint_apply hjn x ⟨i.1, hi⟩
    · simp [hi]

/-- Lifting a `k`-plane `F' ∈ Gr_{k, j}` to `Gr_{k, n}` inside the first `j` coordinates. -/
private def coordSubproj {n j k : ℕ} (hjn : j ≤ n)
    (F' : projectionGrassmannian (EuclideanSpace ℝ (Fin j)) k) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k := by
  let E_emb := (coordEmbed hjn).toContinuousLinearMap
  refine ⟨E_emb.comp (F'.1.comp E_emb.adjoint), ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      show F'.1.adjoint = F'.1 from F'.2.1, ContinuousLinearMap.comp_assoc]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change E_emb (F'.1 (E_emb.adjoint (E_emb (F'.1 (E_emb.adjoint x))))) =
      E_emb (F'.1 (E_emb.adjoint x))
    have hcomp := congrArg (fun T ↦ T (F'.1 (E_emb.adjoint x))) (coordEmbed_adjoint_comp hjn)
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp, show F'.1 (F'.1 (E_emb.adjoint x)) = F'.1 (E_emb.adjoint x) from
      congr($(F'.2.2.1.eq) (E_emb.adjoint x))]
  · change LinearMap.trace ℝ _ (E_emb.comp (F'.1.comp E_emb.adjoint)).toLinearMap = (k : ℝ)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc,
      ← ContinuousLinearMap.toLinearMap_comp, coordEmbed_adjoint_comp hjn]
    change LinearMap.trace ℝ _ (F'.1.toLinearMap.comp LinearMap.id) = (k : ℝ)
    rw [LinearMap.comp_id, F'.2.2.2]

private lemma continuous_coordSubproj {n j k : ℕ} (hjn : j ≤ n) :
    Continuous (coordSubproj (n := n) (j := j) (k := k) hjn) := by
  let E_emb := (coordEmbed hjn).toContinuousLinearMap
  refine continuous_induced_rng.2 ?_
  change Continuous fun F' : projectionGrassmannian (EuclideanSpace ℝ (Fin j)) k ↦
    E_emb.comp (F'.1.comp E_emb.adjoint)
  exact continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)

/-- Volume of `M.map E*.adjoint` in `ℝ^j` equals `M.projVol (stdCoordProj n j hjn)`. -/
private lemma volume_real_map_coordEmbed_adjoint {n j : ℕ} (hjn : j ≤ n)
    (M : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (volume : Measure (EuclideanSpace ℝ (Fin j))).real
        ((M.map (coordEmbed hjn).toContinuousLinearMap.adjoint :
          ConvexBody (EuclideanSpace ℝ (Fin j))) : Set _) =
      M.projVol (stdCoordProj n j hjn) := by
  let P₀ := stdCoordProj n j hjn
  let W := LinearMap.range P₀.1.toLinearMap
  have hmemW (y : EuclideanSpace ℝ (Fin j)) : coordEmbed hjn y ∈ W := by
    refine ⟨coordEmbed hjn y, ?_⟩
    change P₀.1 (coordEmbed hjn y) = coordEmbed hjn y
    rw [← coordEmbed_comp_adjoint hjn]
    change coordEmbed hjn (((coordEmbed hjn).toContinuousLinearMap.adjoint.comp
      (coordEmbed hjn).toContinuousLinearMap) y) = _
    rw [coordEmbed_adjoint_comp hjn]; rfl
  have hsurj (z : W) :
      coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint z.1) = z.1 := by
    rcases z with ⟨z, x, rfl⟩
    change ((coordEmbed hjn).toContinuousLinearMap.comp
      (coordEmbed hjn).toContinuousLinearMap.adjoint) (P₀.1 x) = P₀.1 x
    rw [coordEmbed_comp_adjoint hjn]; exact congr($(P₀.2.2.1.eq) x)
  let eW : EuclideanSpace ℝ (Fin j) ≃ₗᵢ[ℝ] W :=
    { toFun := fun y ↦ ⟨coordEmbed hjn y, hmemW y⟩
      invFun := fun z ↦ (coordEmbed hjn).toContinuousLinearMap.adjoint z.1
      left_inv := fun y ↦ by
        change ((coordEmbed hjn).toContinuousLinearMap.adjoint.comp
          (coordEmbed hjn).toContinuousLinearMap) y = y
        rw [coordEmbed_adjoint_comp hjn]; rfl
      right_inv := fun z ↦ Subtype.ext (hsurj z)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (coordEmbed hjn) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (coordEmbed hjn) _ _)
      norm_map' := fun y ↦ (coordEmbed hjn).norm_map y }
  have hpre : eW.toMeasurableEquiv ⁻¹' (Subtype.val ⁻¹' (P₀.1 '' (M : Set _)) : Set W) =
      ((M.map (coordEmbed hjn).toContinuousLinearMap.adjoint : ConvexBody _) : Set _) := by
    ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, coe_map,
      Set.mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩⟩
    · have h1 : coordEmbed hjn y = P₀.1 x := hxy.symm
      have h2 := congrArg (coordEmbed hjn).toContinuousLinearMap.adjoint h1
      have h3 : (coordEmbed hjn).toContinuousLinearMap.adjoint (coordEmbed hjn y) = y := by
        change ((coordEmbed hjn).toContinuousLinearMap.adjoint.comp
          (coordEmbed hjn).toContinuousLinearMap) y = y
        rw [coordEmbed_adjoint_comp hjn]; rfl
      have h4 : (coordEmbed hjn).toContinuousLinearMap.adjoint (P₀.1 x) =
          (coordEmbed hjn).toContinuousLinearMap.adjoint x := by
        rw [show P₀.1 x = coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint x) from
          (congrFun (congrArg DFunLike.coe (coordEmbed_comp_adjoint hjn)) x).symm]
        change ((coordEmbed hjn).toContinuousLinearMap.adjoint.comp
          (coordEmbed hjn).toContinuousLinearMap) _ = _
        rw [coordEmbed_adjoint_comp hjn]; rfl
      rw [h3, h4] at h2; exact h2.symm
    · rw [← hxy]; change P₀.1 x = ((coordEmbed hjn).toContinuousLinearMap.comp
        (coordEmbed hjn).toContinuousLinearMap.adjoint) x
      rw [coordEmbed_comp_adjoint hjn]
  rw [projVol_def, ← hpre, Measure.real, Measure.real,
    eW.measurePreserving.measure_preimage_equiv]

/-- Projection volume of `M.map E*.adjoint` onto `F' ∈ Gr_{k, j}` equals
`M.projVol (coordSubproj hjn F')`. -/
private lemma projVol_map_coordEmbed_adjoint {n j k : ℕ} (hjn : j ≤ n)
    (M : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (F' : projectionGrassmannian (EuclideanSpace ℝ (Fin j)) k) :
    (M.map (coordEmbed hjn).toContinuousLinearMap.adjoint).projVol F' =
      M.projVol (coordSubproj hjn F') := by
  let E_emb := (coordEmbed hjn).toContinuousLinearMap
  let W₁ := LinearMap.range F'.1.toLinearMap
  let W₂ := LinearMap.range (coordSubproj hjn F').1.toLinearMap
  have hmem₂ (y : W₁) : E_emb y.1 ∈ W₂ := by
    rcases y with ⟨_, x, rfl⟩
    have hx : E_emb.adjoint (E_emb x) = x := by
      change (E_emb.adjoint.comp E_emb) x = x; rw [coordEmbed_adjoint_comp hjn]; rfl
    exact ⟨E_emb x, by change E_emb (F'.1 (E_emb.adjoint (E_emb x))) = E_emb (F'.1 x); rw [hx]⟩
  have hmem₁ (z : W₂) : E_emb.adjoint z.1 ∈ W₁ := by
    rcases z with ⟨_, x, rfl⟩
    have hx : E_emb.adjoint (E_emb (F'.1 (E_emb.adjoint x))) = F'.1 (E_emb.adjoint x) := by
      change (E_emb.adjoint.comp E_emb) _ = _; rw [coordEmbed_adjoint_comp hjn]; rfl
    exact ⟨E_emb.adjoint x, hx.symm⟩
  let eW : W₁ ≃ₗᵢ[ℝ] W₂ :=
    { toFun := fun y ↦ ⟨E_emb y.1, hmem₂ y⟩
      invFun := fun z ↦ ⟨E_emb.adjoint z.1, hmem₁ z⟩
      left_inv := fun y ↦ Subtype.ext <| by
        change (E_emb.adjoint.comp E_emb) y.1 = y.1; rw [coordEmbed_adjoint_comp hjn]; rfl
      right_inv := fun z ↦ Subtype.ext <| by
        rcases z with ⟨_, x, rfl⟩
        change E_emb ((E_emb.adjoint.comp E_emb) (F'.1 (E_emb.adjoint x))) =
          E_emb (F'.1 (E_emb.adjoint x))
        rw [coordEmbed_adjoint_comp hjn]; rfl
      map_add' := fun _ _ ↦ Subtype.ext (map_add E_emb _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul E_emb _ _)
      norm_map' := fun y ↦ (coordEmbed hjn).norm_map y.1 }
  have hpre : eW.toMeasurableEquiv ⁻¹'
        (Subtype.val ⁻¹' ((coordSubproj hjn F').1 '' (M : Set _)) : Set W₂) =
      (Subtype.val ⁻¹' (F'.1 '' (M.map E_emb.adjoint : Set _)) : Set W₁) := by
    ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, coe_map,
      Set.mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨E_emb.adjoint x, ⟨x, hx, rfl⟩, ?_⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, ?_⟩⟩
    · have h1 := congrArg E_emb.adjoint hxy
      change (E_emb.adjoint.comp E_emb) (F'.1 (E_emb.adjoint x)) = (E_emb.adjoint.comp E_emb) y.1
        at h1
      rwa [coordEmbed_adjoint_comp hjn, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply] at h1
    · change E_emb (F'.1 (E_emb.adjoint x)) = E_emb y.1; rw [hxy]
  rw [projVol_def, projVol_def, ← hpre, Measure.real, Measure.real,
    eW.measurePreserving.measure_preimage_equiv]

/-- Right derivative at `0` of `(K + max t 0 • L).projVol P` (`1 ≤ j ≤ n`) via coordinate
pullback along `Q ∈ O(n)` with `P = orthConjProj Q (stdCoordProj n j hjn)`, together with the
monotonicity difference-quotient bound on `(0, 1]`. -/
private lemma hasDerivWithinAt_and_bound_projVol_add_smul {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    let U := orthToLinearIsometryEquiv Q
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
      (coordEmbed hjn).toContinuousLinearMap.adjoint.comp U.symm.toContinuousLinearMap
    let P := orthConjProj Q (stdCoordProj n j hjn)
    HasDerivWithinAt
      (fun t : ℝ ↦ (K + max t 0 • L).projVol P)
      ((j : ℝ) * mixedVolume (fun r : Fin j ↦ if r.1 < j - 1 then K.map T else L.map T))
      (Set.Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ ((K + t • L).projVol P - K.projVol P) / t ∧
      ((K + t • L).projVol P - K.projVol P) / t ≤ (K + L).projVol P - K.projVol P := by
  intro U T P
  have hmap_add (t : ℝ) : (K + t • L).map T = K.map T + t • L.map T := by
    ext y; simp only [coe_map, coe_add, coe_smul, Set.mem_image, Set.mem_add, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨T a, ⟨a, ha, rfl⟩, t • T b, ⟨T b, ⟨b, hb, rfl⟩, rfl⟩, by rw [map_add, map_smul]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a + t • b, ⟨a, ha, t • b, ⟨b, hb, rfl⟩, rfl⟩, by rw [map_add, map_smul]⟩
  have hvol_eq (M : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      M.projVol P =
        (volume : Measure (EuclideanSpace ℝ (Fin j))).real ((M.map T : ConvexBody _) : Set _) := by
    have horth := (projVol_orth Q⁻¹ M P).symm
    have hinv : orthConjProj Q⁻¹ P = stdCoordProj n j hjn := by
      simp [P, ← orthConjProj_mul]
    have hUinv : (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap =
        U.symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x ↦ by
        change orthToLinearIsometryEquiv Q⁻¹ x = U.symm x
        rw [map_inv]; rfl
    have hcomp_map : (M.map U.symm.toContinuousLinearMap).map
        (coordEmbed hjn).toContinuousLinearMap.adjoint = M.map T := by
      ext y; simp [T, coe_map, Set.image_image]
    rw [horth, hinv, hUinv, ← volume_real_map_coordEmbed_adjoint hjn, hcomp_map]
  refine ⟨?_, fun t ht0 ht1 ↦ ?_⟩
  · have hcongr : ∀ t : ℝ, (K + max t 0 • L).projVol P =
        (volume : Measure (EuclideanSpace ℝ (Fin j))).real
          ((K.map T + max t 0 • L.map T : ConvexBody _) : Set _) := fun t ↦ by
      rw [hvol_eq, hmap_add]
    simp_rw [hcongr]
    exact hasDerivWithinAt_volume_real_add_smul hj1 (K.map T) (L.map T)
  · let F : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin j)) :=
      fun r ↦ if r.1 = 0 then K.map T else L.map T
    have hexp (s : ℝ) (hs : 0 ≤ s) :
        (K + s • L).projVol P =
          ∑ w : Fin j → Fin 2,
            mixedVolume (F ∘ w) * ∏ i : Fin j, (if (w i).1 = 0 then (1 : ℝ) else s) := by
      let coeff : Fin 2 → ℝ := fun r ↦ if r.1 = 0 then 1 else s
      have hsum : (∑ r : Fin 2, coeff r • F r) = K.map T + s • L.map T := by
        rw [Fin.sum_univ_two]
        have h1K : (1 : ℝ) • K.map T = K.map T := SetLike.coe_injective (by rw [coe_smul, one_smul])
        simp [coeff, F, h1K]
      rw [hvol_eq, hmap_add s, ← hsum, volume_sum_smul_eq_sum_mixedVolume hj1 F coeff
        (fun r ↦ by dsimp [coeff]; split_ifs <;> linarith)]
    let Spos : Finset (Fin j → Fin 2) :=
      Finset.univ.filter (fun w : Fin j → Fin 2 ↦ ∃ i : Fin j, (w i).1 ≠ 0)
    have hsplit (s : ℝ) (hs : 0 ≤ s) :
        (K + s • L).projVol P = K.projVol P + ∑ w ∈ Spos,
          mixedVolume (F ∘ w) * s ^ (Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card := by
      rw [hexp s hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun w : Fin j → Fin 2 ↦ ∃ i : Fin j, (w i).1 ≠ 0)]
      have hzero_part :
          (∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin 2 ↦ ¬ ∃ i : Fin j, (w i).1 ≠ 0),
            mixedVolume (F ∘ w) * ∏ i : Fin j, (if (w i).1 = 0 then (1 : ℝ) else s)) =
            K.projVol P := by
        have hsing : Finset.univ.filter (fun w : Fin j → Fin 2 ↦ ¬ ∃ i : Fin j, (w i).1 ≠ 0) =
            {fun _ ↦ 0} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not,
            Finset.mem_singleton]
          exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h ↦ by subst h; intro i; rfl⟩
        rw [hsing, Finset.sum_singleton]
        have hF0 : F ∘ (fun _ : Fin j ↦ (0 : Fin 2)) = fun _ ↦ K.map T := funext fun _ ↦ rfl
        have hp0 : (∏ i : Fin j, (if ((0 : Fin 2)).1 = 0 then (1 : ℝ) else s)) = 1 := by simp
        rw [hF0, hp0, mul_one, mixedVolume_const hj1, ← hvol_eq]
      have hpos_part :
          (∑ w ∈ Spos, mixedVolume (F ∘ w) * ∏ i : Fin j, (if (w i).1 = 0 then (1 : ℝ) else s)) =
            ∑ w ∈ Spos,
              mixedVolume (F ∘ w) * s ^ (Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin j ↦ (w i).1 ≠ 0)]
        have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin j ↦ (w i).1 ≠ 0),
            (if (w i).1 = 0 then (1 : ℝ) else s)) =
            s ^ (Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card := by
          have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin j ↦ (w i).1 ≠ 0),
              (if (w i).1 = 0 then (1 : ℝ) else s) = s := fun i hi ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2
          rw [Finset.prod_congr rfl h1, Finset.prod_const]
        have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin j ↦ ¬ (w i).1 ≠ 0),
            (if (w i).1 = 0 then (1 : ℝ) else s)) = 1 := by
          have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin j ↦ ¬ (w i).1 ≠ 0),
              (if (w i).1 = 0 then (1 : ℝ) else s) = 1 := fun i hi ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (not_not.mp (Finset.mem_filter.mp hi).2) h
          rw [Finset.prod_congr rfl h2, Finset.prod_const_one]
        rw [hp1, hp2, mul_one]
      rw [hpos_part, hzero_part, add_comm]
    have hquot : ((K + t • L).projVol P - K.projVol P) / t =
        ∑ w ∈ Spos,
          mixedVolume (F ∘ w) * t ^ ((Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card - 1) := by
      rw [hsplit t ht0.le, add_sub_cancel_left, Finset.sum_div]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hw).2
      have hcard_pos : 1 ≤ (Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      have hpow : t ^ (Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card =
          t ^ ((Finset.univ.filter (fun i ↦ (w i).1 ≠ 0)).card - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
      rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ ht0.ne']
    have hdiff1 : (K + L).projVol P - K.projVol P = ∑ w ∈ Spos, mixedVolume (F ∘ w) := by
      have h1 := hsplit 1 zero_le_one
      have hKL : K + (1 : ℝ) • L = K + L := by
        have h1L : (1 : ℝ) • L = L := SetLike.coe_injective (by rw [coe_smul, one_smul])
        rw [h1L]
      rw [hKL] at h1
      simp only [one_pow, mul_one] at h1
      linarith
    rw [hquot, hdiff1]
    exact ⟨Finset.sum_nonneg fun w _ ↦
        mul_nonneg (mixedVolume_nonneg _) (pow_nonneg ht0.le _),
      Finset.sum_le_sum fun w _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1) (mixedVolume_nonneg _)⟩

private lemma coordEmbed_adjoint_unitBall {n j : ℕ} (hjn : j ≤ n) :
    (unitBall n).map (coordEmbed hjn).toContinuousLinearMap.adjoint = unitBall j := by
  ext y; simp only [coe_map, coe_unitBall, Set.mem_image, mem_closedBall_zero_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨coordEmbed hjn y, ?_, ?_⟩⟩
  · rw [← hxy]
    have hnorm : ‖(coordEmbed hjn).toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
      have h1 : ‖coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint x)‖ ≤ ‖x‖ := by
        rw [show coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint x) =
          (stdCoordProj n j hjn).1 x from
          congrFun (congrArg DFunLike.coe (coordEmbed_comp_adjoint hjn)) x, coe_stdCoordProj]
        exact Submodule.norm_starProjection_apply_le _ x
      rwa [(coordEmbed hjn).norm_map] at h1
    exact hnorm.trans hx
  · rwa [(coordEmbed hjn).norm_map]
  · change ((coordEmbed hjn).toContinuousLinearMap.adjoint.comp
      (coordEmbed hjn).toContinuousLinearMap) y = y
    rw [coordEmbed_adjoint_comp hjn]; rfl

private lemma coordEmbed_adjoint_orthDisk_e0 {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (orthDisk (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))).map
        (coordEmbed hjn).toContinuousLinearMap.adjoint =
      orthDisk (EuclideanSpace.single (⟨0, hj1⟩ : Fin j) (1 : ℝ)) := by
  ext y; simp only [coe_map, coe_orthDisk, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ⟨coordEmbed hjn y, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [← hxy]
    refine ⟨?_, ?_⟩
    · have h1 : ‖coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint x)‖ ≤ ‖x‖ := by
        rw [show coordEmbed hjn ((coordEmbed hjn).toContinuousLinearMap.adjoint x) =
          (stdCoordProj n j hjn).1 x from
          congrFun (congrArg DFunLike.coe (coordEmbed_comp_adjoint hjn)) x, coe_stdCoordProj]
        exact Submodule.norm_starProjection_apply_le _ x
      rw [(coordEmbed hjn).norm_map] at h1; exact h1.trans hx1
    · simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
        at hx2 ⊢
      rwa [coordEmbed_adjoint_apply hjn]
  · rwa [(coordEmbed hjn).norm_map]
  · simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      coordEmbed_apply_ofLp hjn] at hy2 ⊢
    rwa [dite_eq_left_of_eq_true (eq_true (show 0 < j by omega))]
  · change ((coordEmbed hjn).toContinuousLinearMap.adjoint.comp
      (coordEmbed hjn).toContinuousLinearMap) y = y
    rw [coordEmbed_adjoint_comp hjn]; rfl

/-- Inductive step for **Kubota's formula**: if Kubota's formula holds at dimension `j`
(`2 ≤ j ≤ n - 1`), then it holds at dimension `j - 1`. -/
private lemma kubota_step {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (ih : ∀ M : ConvexBody (EuclideanSpace ℝ (Fin n)),
      quermassintegralMixed (n - j) M =
        (unitBallVol n / unitBallVol j) *
          ∫ P, M.projVol P ∂grassmannianMeasure n j (by omega))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - (j - 1)) K =
      (unitBallVol n / unitBallVol (j - 1)) *
        ∫ F, K.projVol F ∂grassmannianMeasure n (j - 1) (by omega) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B := unitBall n
  let γ := orthogonalHaarProbMeasure n
  have hjn_le : j ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  let T (Q : Matrix.orthogonalGroup (Fin n) ℝ) : E →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    (coordEmbed hjn_le).toContinuousLinearMap.adjoint.comp
      (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap
  let Pmap (Q : Matrix.orthogonalGroup (Fin n) ℝ) : projectionGrassmannian E j :=
    orthConjProj Q (stdCoordProj n j hjn_le)
  have hBT (Q : Matrix.orthogonalGroup (Fin n) ℝ) : B.map (T Q) = unitBall j := by
    have hU : B.map (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap = B := by
      ext y; simp only [coe_map, B, coe_unitBall, Set.mem_image, mem_closedBall_zero_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa using hx,
        fun hy ↦ ⟨orthToLinearIsometryEquiv Q y, by rwa [LinearIsometryEquiv.norm_map],
          (orthToLinearIsometryEquiv Q).symm_apply_apply y⟩⟩
    have hcomp : B.map (T Q) =
        (B.map (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap).map
          (coordEmbed hjn_le).toContinuousLinearMap.adjoint :=
      SetLike.coe_injective (by rw [coe_map, coe_map, coe_map, Set.image_image]; rfl)
    rw [hcomp, hU, coordEmbed_adjoint_unitBall hjn_le]
  let slope (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
    (j : ℝ) * mixedVolume (fun r : Fin j ↦ if r.1 < j - 1 then K.map (T Q) else B.map (T Q))
  have hslope_eq (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
      slope Q = (j : ℝ) * (unitBallVol j / unitBallVol (j - 1)) *
        ∫ F', K.projVol (orthConjProj Q (coordSubproj hjn_le F'))
          ∂grassmannianMeasure j (j - 1) (by omega) := by
    dsimp only [slope]
    rw [hBT Q]
    have hW1 : mixedVolume (fun r : Fin j ↦ if r.1 < j - 1 then K.map (T Q) else unitBall j) =
        quermassintegralMixed 1 (K.map (T Q)) := by
      rw [quermassintegralMixed_def]; congr 1; funext r
      simp [show (r.1 < j - 1 ↔ r.1 + 1 < j) by omega]
    rw [hW1, kubota_formula_pred hj2 (K.map (T Q)), ← mul_assoc]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun F' ↦ ?_)
    dsimp only
    have hTeq : T Q = (coordEmbed hjn_le).toContinuousLinearMap.adjoint.comp
        (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x ↦ by
        dsimp [T]; congr 1
        change (orthToLinearIsometryEquiv Q).symm x = orthToLinearIsometryEquiv Q⁻¹ x
        rw [map_inv]; rfl
    have h1 : K.map (T Q) =
        (K.map (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap).map
          (coordEmbed hjn_le).toContinuousLinearMap.adjoint :=
      SetLike.coe_injective (by rw [hTeq, coe_map, coe_map, coe_map, Set.image_image]; rfl)
    have h2 : coordSubproj hjn_le F' = orthConjProj Q⁻¹ (orthConjProj Q (coordSubproj hjn_le F')) :=
      by simp [← orthConjProj_mul]
    rw [h1, projVol_map_coordEmbed_adjoint hjn_le]
    conv_lhs => rw [h2]
    exact projVol_orth Q⁻¹ K (orthConjProj Q (coordSubproj hjn_le F'))
  have hderiv_RHS : HasDerivWithinAt
      (fun t : ℝ ↦ ∫ P, (K + max t 0 • B).projVol P ∂grassmannianMeasure n j hjn_le)
      ((j : ℝ) * (unitBallVol j / unitBallVol (j - 1)) *
        ∫ F, K.projVol F ∂grassmannianMeasure n (j - 1) (by omega))
      (Set.Ici 0) 0 := by
    have hmap_int (t : ℝ) :
        ∫ P, (K + max t 0 • B).projVol P ∂grassmannianMeasure n j hjn_le =
          ∫ Q, (K + max t 0 • B).projVol (Pmap Q) ∂γ := by
      rw [grassmannianMeasure_def, integral_map (measurable_orthConjProj_left _).aemeasurable
        (continuous_projVol_right _).aestronglyMeasurable]
    simp_rw [hmap_int]
    have hK0 : K + max (0 : ℝ) 0 • B = K := by
      have h0B : (0 : ℝ) • B = (0 : ConvexBody E) :=
        SetLike.coe_injective (by rw [coe_smul, Set.zero_smul_set B.nonempty, coe_zero])
      rw [max_self, h0B, add_zero]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi (0 : ℝ) := by
      ext t; simp [lt_iff_le_and_ne, eq_comm]
    rw [hset]
    let dq (t : ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
      ((K + max t 0 • B).projVol (Pmap Q) - K.projVol (Pmap Q)) / t
    have hintM (M : ConvexBody E) : Integrable (fun Q ↦ M.projVol (Pmap Q)) γ :=
      ((continuous_projVol_right M).comp
        (continuous_orthConjProj_left _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcongr_slope :
        (fun t : ℝ ↦ ∫ Q, dq t Q ∂γ) =ᶠ[𝓝[>] (0 : ℝ)]
          _root_.slope (fun s : ℝ ↦ ∫ Q, (K + max s 0 • B).projVol (Pmap Q) ∂γ) 0 := by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [slope_def_field, sub_zero, hK0, ← integral_sub (hintM (K + max t 0 • B)) (hintM K),
        ← integral_div]
    refine Tendsto.congr' hcongr_slope ?_
    let dom (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
      ‖(K + B).projVol (Pmap Q) - K.projVol (Pmap Q)‖
    have hdom_cont : Continuous dom :=
      (((continuous_projVol_right (K + B)).comp (continuous_orthConjProj_left _)).sub
        ((continuous_projVol_right K).comp (continuous_orthConjProj_left _))).norm
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ Q, dq t Q ∂γ) (𝓝[>] 0) (𝓝 (∫ Q, slope Q ∂γ)) := by
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_
        (hdom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact ((((continuous_projVol_right _).comp (continuous_orthConjProj_left _)).sub
          ((continuous_projVol_right _).comp (continuous_orthConjProj_left _))).div_const
            t).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
        refine Eventually.of_forall fun Q ↦ ?_
        have hb := (hasDerivWithinAt_and_bound_projVol_add_smul hj1 hjn_le K B Q).2 t ht0 ht1.le
        dsimp only [dq, Pmap]
        rw [max_eq_left ht0.le, Real.norm_of_nonneg hb.1]
        exact hb.2.trans (le_abs_self _)
      · refine Eventually.of_forall fun Q ↦ ?_
        have hd := (hasDerivWithinAt_and_bound_projVol_add_smul hj1 hjn_le K B Q).1
        rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [slope_def_field, sub_zero, hK0]
    have hint_eval : ∫ Q, slope Q ∂γ =
        (j : ℝ) * (unitBallVol j / unitBallVol (j - 1)) *
          ∫ F, K.projVol F ∂grassmannianMeasure n (j - 1) (by omega) := by
      simp_rw [hslope_eq, integral_const_mul]
      congr 1
      let ν' := grassmannianMeasure j (j - 1) (by omega)
      have : CompactSpace (projectionGrassmannian (EuclideanSpace ℝ (Fin j)) (j - 1)) :=
        isCompact_iff_compactSpace.mp isCompact_projectionGrassmannian
      let G : Matrix.orthogonalGroup (Fin n) ℝ ×
          projectionGrassmannian (EuclideanSpace ℝ (Fin j)) (j - 1) → ℝ :=
        fun p ↦ K.projVol (orthConjProj p.1 (coordSubproj hjn_le p.2))
      have hG_cont : Continuous G :=
        (continuous_projVol_right K).comp ((continuous_orthConjProj n (j - 1)).comp
          (continuous_fst.prodMk ((continuous_coordSubproj hjn_le).comp continuous_snd)))
      rw [show (∫ Q, ∫ F', G (Q, F') ∂ν' ∂γ) = ∫ F', ∫ Q, G (Q, F') ∂γ ∂ν' from
        integral_integral_swap
          (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G))]
      have hinner (F' : projectionGrassmannian (EuclideanSpace ℝ (Fin j)) (j - 1)) :
          ∫ Q, G (Q, F') ∂γ = ∫ F, K.projVol F ∂grassmannianMeasure n (j - 1) (by omega) := by
        obtain ⟨R, hR⟩ := exists_orthConjProj_eq (stdCoordProj n (j - 1) (by omega))
          (coordSubproj hjn_le F')
        dsimp only [G]
        simp_rw [← hR, ← orthConjProj_mul]
        rw [integral_mul_right_eq_self
          (fun Q ↦ K.projVol (orthConjProj Q (stdCoordProj n (j - 1) (by omega)))) R,
          grassmannianMeasure_def, integral_map (measurable_orthConjProj_left _).aemeasurable
            (continuous_projVol_right K).aestronglyMeasurable]
      simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]
    rwa [hint_eval] at hlim_int
  have hderiv_LHS : HasDerivWithinAt
      (fun t : ℝ ↦ quermassintegralMixed (n - j) (K + max t 0 • B))
      ((j : ℝ) * quermassintegralMixed (n - (j - 1)) K) (Set.Ici 0) 0 := by
    have h1 : (fun t : ℝ ↦ quermassintegralMixed (n - j) (K + max t 0 • B)) =
        fun t : ℝ ↦ mixedVolume (fun r : Fin n ↦ if r.1 < j then K + max t 0 • B else B) :=
      funext fun t ↦ by
        rw [quermassintegralMixed_def]; congr 1; funext r
        simp [B, show (r.1 + (n - j) < n ↔ r.1 < j) by omega]
    have h2 : mixedVolume (fun r : Fin n ↦ if r.1 < j - 1 then K else B) =
        quermassintegralMixed (n - (j - 1)) K := by
      rw [quermassintegralMixed_def]; congr 1; funext r
      simp [B, show (r.1 < j - 1 ↔ r.1 + (n - (j - 1)) < n) by omega]
    rw [h1, ← h2]
    exact hasDerivWithinAt_mixedVolume_prefix_const j hj1 hjn_le K B
  have hd_eq : (j : ℝ) * quermassintegralMixed (n - (j - 1)) K =
      (unitBallVol n / unitBallVol j) *
        ((j : ℝ) * (unitBallVol j / unitBallVol (j - 1)) *
          ∫ F, K.projVol F ∂grassmannianMeasure n (j - 1) (by omega)) := by
    have hd_rhs2 := hderiv_RHS.const_mul (unitBallVol n / unitBallVol j)
    have hfun_eq : (fun t : ℝ ↦ quermassintegralMixed (n - j) (K + max t 0 • B)) =
        fun t : ℝ ↦ (unitBallVol n / unitBallVol j) *
          ∫ P, (K + max t 0 • B).projVol P ∂grassmannianMeasure n j hjn_le :=
      funext fun t ↦ ih (K + max t 0 • B)
    exact hderiv_LHS.derivWithin (uniqueDiffWithinAt_Ici 0) ▸
      (hfun_eq ▸ hd_rhs2).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvol_j : unitBallVol j ≠ 0 := (unitBallVol_pos j).ne'
  have hvol_jm1 : unitBallVol (j - 1) ≠ 0 := (unitBallVol_pos (j - 1)).ne'
  field_simp [hj_ne, hvol_j, hvol_jm1] at hd_eq ⊢
  linarith

/-- Inductive step for the **fiber Kubota formula**: if the fiber Kubota formula holds at dimension
`j` (`2 ≤ j ≤ n - 1`), then it holds at dimension `j - 1`. -/
private lemma fiber_kubota_step {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (ih : ∀ (M : ConvexBody (EuclideanSpace ℝ (Fin n)))
        (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      grassmannRadonToOne n j (by omega) (by omega) M.projVol v =
        ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
          mixedVolume (fun r : Fin n ↦ if r.1 < j then M else orthDisk v.1))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n (j - 1) (by omega) (by omega) K.projVol u =
      ((n : ℝ) * unitBallVol (j - 1 - 1) / (((j - 1 : ℕ) : ℝ) * unitBallVol (n - 1))) *
        mixedVolume (fun r : Fin n ↦ if r.1 < j - 1 then K else orthDisk u.1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  let D := orthDisk u.1
  let Qu := orthOfSphereVec hn1 u
  let γ' := orthogonalHaarProbMeasure (n - 1)
  let Qmap (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
    Qu * orthBlockEmbed hn1 Q'
  let Pmap (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : projectionGrassmannian E j :=
    orthConjProj (Qmap Q') (stdCoordProj n j hjn_le)
  let T (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : E →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    (coordEmbed hjn_le).toContinuousLinearMap.adjoint.comp
      (orthToLinearIsometryEquiv (Qmap Q')).symm.toContinuousLinearMap
  let e0j : Metric.sphere (0 : EuclideanSpace ℝ (Fin j)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hj1⟩ (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  have hDT (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : D.map (T Q') = orthDisk e0j.1 := by
    let e0n : E := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ)
    have hQe0 : orthToLinearIsometryEquiv (Qmap Q') e0n = u.1 := by
      change orthToLinearIsometryEquiv (Qu * orthBlockEmbed hn1 Q') e0n = u.1
      rw [map_mul]; change orthToLinearIsometryEquiv Qu
        (orthToLinearIsometryEquiv (orthBlockEmbed hn1 Q') e0n) = u.1
      rw [orthToLinearIsometryEquiv_orthBlockEmbed_single_zero hn1 Q',
        orthToLinearIsometryEquiv_orthOfSphereVec hn1 u]
    have hUsymm_u : (orthToLinearIsometryEquiv (Qmap Q')).symm u.1 = e0n :=
      (orthToLinearIsometryEquiv (Qmap Q')).injective <| by
        rw [LinearIsometryEquiv.apply_symm_apply, hQe0]
    have hcomp : D.map (T Q') =
        (D.map (orthToLinearIsometryEquiv (Qmap Q')).symm.toContinuousLinearMap).map
          (coordEmbed hjn_le).toContinuousLinearMap.adjoint :=
      SetLike.coe_injective (by rw [coe_map, coe_map, coe_map, Set.image_image]; rfl)
    rw [hcomp, orthDisk_map_linearIsometryEquiv, hUsymm_u,
      coordEmbed_adjoint_orthDisk_e0 hj1 hjn_le]
  let slope (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : ℝ :=
    (j : ℝ) * mixedVolume (fun r : Fin j ↦ if r.1 < j - 1 then K.map (T Q') else D.map (T Q'))
  have hslope_eq (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
      slope Q' = (((j - 1 : ℕ) : ℝ) * unitBallVol (j - 1) / unitBallVol (j - 2)) *
        ∫ F', K.projVol (orthConjProj (Qmap Q') (coordSubproj hjn_le F'))
          ∂grassmannFiberMeasure j (j - 1) (by omega) (by omega) e0j := by
    dsimp only [slope]
    rw [hDT Q']
    have hfk := fiber_kubota_formula_pred hj2 (K.map (T Q')) e0j
    have hpos1 : (0 : ℝ) < unitBallVol (j - 1) := unitBallVol_pos (j - 1)
    have hpos2 : (0 : ℝ) < unitBallVol (j - 2) := unitBallVol_pos (j - 2)
    have hposj1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmv_eq : (j : ℝ) * mixedVolume
          (fun r : Fin j ↦ if r.1 < j - 1 then K.map (T Q') else orthDisk e0j.1) =
        (((j - 1 : ℕ) : ℝ) * unitBallVol (j - 1) / unitBallVol (j - 2)) *
          grassmannRadonToOne j (j - 1) (by omega) (by omega) (K.map (T Q')).projVol e0j := by
      field_simp [hpos1.ne', hpos2.ne', hposj1.ne'] at hfk ⊢
      linarith
    rw [hmv_eq, grassmannRadonToOne_def]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun F' ↦ ?_)
    dsimp only
    have hTeq : T Q' = (coordEmbed hjn_le).toContinuousLinearMap.adjoint.comp
        (orthToLinearIsometryEquiv (Qmap Q')⁻¹).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x ↦ by
        dsimp [T]; congr 1
        change (orthToLinearIsometryEquiv (Qmap Q')).symm x =
          orthToLinearIsometryEquiv (Qmap Q')⁻¹ x
        rw [map_inv]; rfl
    have h1 : K.map (T Q') =
        (K.map (orthToLinearIsometryEquiv (Qmap Q')⁻¹).toContinuousLinearMap).map
          (coordEmbed hjn_le).toContinuousLinearMap.adjoint :=
      SetLike.coe_injective (by rw [hTeq, coe_map, coe_map, coe_map, Set.image_image]; rfl)
    have h2 : coordSubproj hjn_le F' =
        orthConjProj (Qmap Q')⁻¹ (orthConjProj (Qmap Q') (coordSubproj hjn_le F')) :=
      by simp [← orthConjProj_mul]
    rw [h1, projVol_map_coordEmbed_adjoint hjn_le]
    conv_lhs => rw [h2]
    exact projVol_orth (Qmap Q')⁻¹ K (orthConjProj (Qmap Q') (coordSubproj hjn_le F'))
  have hQmap_cont : Continuous Qmap :=
    continuous_const.mul (continuous_orthBlockEmbed hn1)
  have hPmap_cont : Continuous Pmap :=
    (continuous_orthConjProj_left _).comp hQmap_cont
  have hderiv_LHS : HasDerivWithinAt
      (fun t : ℝ ↦ grassmannRadonToOne n j hj1 hjn_le (K + max t 0 • D).projVol u)
      ((((j - 1 : ℕ) : ℝ) * unitBallVol (j - 1) / unitBallVol (j - 2)) *
        grassmannRadonToOne n (j - 1) (by omega) (by omega) K.projVol u)
      (Set.Ici 0) 0 := by
    have hmap_int (t : ℝ) :
        grassmannRadonToOne n j hj1 hjn_le (K + max t 0 • D).projVol u =
          ∫ Q', (K + max t 0 • D).projVol (Pmap Q') ∂γ' := by
      rw [grassmannRadonToOne_def, grassmannFiberMeasure_def,
        integral_map hPmap_cont.measurable.aemeasurable
          (continuous_projVol_right _).aestronglyMeasurable]
    simp_rw [hmap_int]
    have hK0 : K + max (0 : ℝ) 0 • D = K := by
      have h0D : (0 : ℝ) • D = (0 : ConvexBody E) :=
        SetLike.coe_injective (by rw [coe_smul, Set.zero_smul_set D.nonempty, coe_zero])
      rw [max_self, h0D, add_zero]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi (0 : ℝ) := by
      ext t; simp [lt_iff_le_and_ne, eq_comm]
    rw [hset]
    let dq (t : ℝ) (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : ℝ :=
      ((K + max t 0 • D).projVol (Pmap Q') - K.projVol (Pmap Q')) / t
    have hintM (M : ConvexBody E) : Integrable (fun Q' ↦ M.projVol (Pmap Q')) γ' :=
      ((continuous_projVol_right M).comp hPmap_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcongr_slope :
        (fun t : ℝ ↦ ∫ Q', dq t Q' ∂γ') =ᶠ[𝓝[>] (0 : ℝ)]
          _root_.slope (fun s : ℝ ↦ ∫ Q', (K + max s 0 • D).projVol (Pmap Q') ∂γ') 0 := by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [slope_def_field, sub_zero, hK0, ← integral_sub (hintM (K + max t 0 • D)) (hintM K),
        ← integral_div]
    refine Tendsto.congr' hcongr_slope ?_
    let dom (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) : ℝ :=
      ‖(K + D).projVol (Pmap Q') - K.projVol (Pmap Q')‖
    have hdom_cont : Continuous dom :=
      (((continuous_projVol_right (K + D)).comp hPmap_cont).sub
        ((continuous_projVol_right K).comp hPmap_cont)).norm
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ Q', dq t Q' ∂γ') (𝓝[>] 0) (𝓝 (∫ Q', slope Q' ∂γ')) := by
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_
        (hdom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact ((((continuous_projVol_right _).comp hPmap_cont).sub
          ((continuous_projVol_right _).comp hPmap_cont)).div_const t).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
        refine Eventually.of_forall fun Q' ↦ ?_
        have hb := (hasDerivWithinAt_and_bound_projVol_add_smul hj1 hjn_le K D (Qmap Q')).2
          t ht0 ht1.le
        dsimp only [dq, Pmap]
        rw [max_eq_left ht0.le, Real.norm_of_nonneg hb.1]
        exact hb.2.trans (le_abs_self _)
      · refine Eventually.of_forall fun Q' ↦ ?_
        have hd := (hasDerivWithinAt_and_bound_projVol_add_smul hj1 hjn_le K D (Qmap Q')).1
        rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [slope_def_field, sub_zero, hK0]
    have hint_eval : ∫ Q', slope Q' ∂γ' =
        (((j - 1 : ℕ) : ℝ) * unitBallVol (j - 1) / unitBallVol (j - 2)) *
          grassmannRadonToOne n (j - 1) (by omega) (by omega) K.projVol u := by
      simp_rw [hslope_eq, integral_const_mul]
      congr 1
      let ν' := grassmannFiberMeasure j (j - 1) (by omega) (by omega) e0j
      have : CompactSpace (projectionGrassmannian (EuclideanSpace ℝ (Fin j)) (j - 1)) :=
        isCompact_iff_compactSpace.mp isCompact_projectionGrassmannian
      let G : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ×
          projectionGrassmannian (EuclideanSpace ℝ (Fin j)) (j - 1) → ℝ :=
        fun p ↦ K.projVol (orthConjProj (Qmap p.1) (coordSubproj hjn_le p.2))
      have hG_cont : Continuous G :=
        (continuous_projVol_right K).comp ((continuous_orthConjProj n (j - 1)).comp
          ((hQmap_cont.comp continuous_fst).prodMk
            ((continuous_coordSubproj hjn_le).comp continuous_snd)))
      rw [show (∫ Q', ∫ F', G (Q', F') ∂ν' ∂γ') = ∫ F', ∫ Q', G (Q', F') ∂γ' ∂ν' from
        integral_integral_swap
          (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G))]
      have hinner : ∀ᵐ F' ∂ν',
          ∫ Q', G (Q', F') ∂γ' =
            grassmannRadonToOne n (j - 1) (by omega) (by omega) K.projVol u := by
        filter_upwards [ae_mem_grassmannFiber_grassmannFiberMeasure j (j - 1)
          (by omega) (by omega) e0j] with F' hF'
        let F₀ := orthConjProj Qu (coordSubproj hjn_le F')
        have hF₀_fib : F₀ ∈ grassmannFiber n (j - 1) u.1 := by
          rw [mem_grassmannFiber_iff]
          let e0n : E := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ)
          have hQu_e0 : orthToLinearIsometryEquiv Qu e0n = u.1 :=
            orthToLinearIsometryEquiv_orthOfSphereVec hn1 u
          have hQu_inv_u : (orthToLinearIsometryEquiv Qu).symm u.1 = e0n :=
            (orthToLinearIsometryEquiv Qu).injective
              (by rw [LinearIsometryEquiv.apply_symm_apply, hQu_e0])
          have hce : coordEmbed hjn_le e0j.1 = e0n :=
            WithLp.ofLp_injective 2 <| funext fun i ↦ by
              rw [coordEmbed_apply_ofLp]
              by_cases hi0 : i.1 = 0
              · have hi : i.1 < j := by omega
                rw [dite_eq_left_of_eq_true (eq_true hi),
                  show (⟨i.1, hi⟩ : Fin j) = ⟨0, hj1⟩ from Fin.ext hi0,
                  show i = ⟨0, hn1⟩ from Fin.ext hi0]
                change (EuclideanSpace.single (⟨0, hj1⟩ : Fin j) (1 : ℝ)).ofLp ⟨0, hj1⟩ =
                  (EuclideanSpace.single (⟨0, hn1⟩ : Fin n) (1 : ℝ)).ofLp ⟨0, hn1⟩
                simp
              · have hin : i ≠ ⟨0, hn1⟩ := fun h ↦ hi0 (congrArg Fin.val h)
                have hrhs : e0n.ofLp i = 0 := by simp [e0n, hin]
                rw [hrhs]
                by_cases hi : i.1 < j
                · rw [dite_eq_left_of_eq_true (eq_true hi)]
                  have hij : (⟨i.1, hi⟩ : Fin j) ≠ ⟨0, hj1⟩ := fun h ↦ hi0 (congrArg Fin.val h)
                  simp [e0j, hij]
                · rw [dite_eq_right_of_eq_false (eq_false hi)]
          have hadj_e0 : (coordEmbed hjn_le).toContinuousLinearMap.adjoint e0n = e0j.1 := by
            rw [← hce]; change ((coordEmbed hjn_le).toContinuousLinearMap.adjoint.comp
              (coordEmbed hjn_le).toContinuousLinearMap) e0j.1 = e0j.1
            rw [coordEmbed_adjoint_comp hjn_le]; rfl
          change orthToLinearIsometryEquiv Qu ((coordSubproj hjn_le F').1
            ((orthToLinearIsometryEquiv Qu).symm u.1)) = u.1
          rw [hQu_inv_u]
          change orthToLinearIsometryEquiv Qu (coordEmbed hjn_le
            (F'.1 ((coordEmbed hjn_le).toContinuousLinearMap.adjoint e0n))) = u.1
          rw [hadj_e0, hF', hce, hQu_e0]
        let φ : Matrix.orthogonalGroup (Fin (n - 1)) ℝ → projectionGrassmannian E (j - 1) :=
          fun Q' ↦ orthConjProj (Qu * orthBlockEmbed hn1 Q' * Qu⁻¹) F₀
        have hφ_eq (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
            φ Q' = orthConjProj (Qmap Q') (coordSubproj hjn_le F') := by
          dsimp only [φ, F₀, Qmap]
          rw [← orthConjProj_mul, show (Qu * orthBlockEmbed hn1 Q' * Qu⁻¹) * Qu =
            Qu * orthBlockEmbed hn1 Q' by group]
        have hφ_cont : Continuous φ := by
          rw [show φ = fun Q' ↦ orthConjProj (Qmap Q') (coordSubproj hjn_le F') from funext hφ_eq]
          exact (continuous_orthConjProj_left _).comp hQmap_cont
        have hmap_φ : γ'.map φ = grassmannFiberMeasure n (j - 1) (by omega) (by omega) u := by
          have : IsProbabilityMeasure (γ'.map φ) :=
            (Measure.isProbabilityMeasure_map_iff hφ_cont.measurable.aemeasurable).2 inferInstance
          refine eq_grassmannFiberMeasure_of_stabInvariant n (j - 1) (by omega) (by omega) u _ ?_ ?_
          · refine (ae_map_iff hφ_cont.measurable.aemeasurable
              (isClosed_grassmannFiber n (j - 1) u.1).measurableSet).2
              (Eventually.of_forall fun Q' ↦ ?_)
            dsimp only [φ]
            have hact_u :
                orthToLinearIsometryEquiv (Qu * orthBlockEmbed hn1 Q' * Qu⁻¹) u.1 = u.1 := by
              let e0n : E := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ)
              have hQu_e0 : orthToLinearIsometryEquiv Qu e0n = u.1 :=
                orthToLinearIsometryEquiv_orthOfSphereVec hn1 u
              have hQu_inv : orthToLinearIsometryEquiv Qu⁻¹ u.1 = e0n := by
                rw [map_inv]
                change (orthToLinearIsometryEquiv Qu).symm u.1 = e0n
                rw [← hQu_e0, LinearIsometryEquiv.symm_apply_apply]
              rw [map_mul, map_mul]; change orthToLinearIsometryEquiv Qu
                (orthToLinearIsometryEquiv (orthBlockEmbed hn1 Q')
                  (orthToLinearIsometryEquiv Qu⁻¹ u.1)) = u.1
              rw [hQu_inv, orthToLinearIsometryEquiv_orthBlockEmbed_single_zero hn1 Q', hQu_e0]
            rw [← hact_u]
            exact (orthConjProj_mem_grassmannFiber_iff _).mpr hF₀_fib
          · intro S hSu
            let e0n : E := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ)
            have hQu_e0 : orthToLinearIsometryEquiv Qu e0n = u.1 :=
              orthToLinearIsometryEquiv_orthOfSphereVec hn1 u
            have hfix : orthToLinearIsometryEquiv (Qu⁻¹ * S * Qu) e0n = e0n := by
              rw [map_mul, map_mul, map_inv]
              change (orthToLinearIsometryEquiv Qu).symm
                (orthToLinearIsometryEquiv S (orthToLinearIsometryEquiv Qu e0n)) = e0n
              rw [hQu_e0, hSu, ← hQu_e0, LinearIsometryEquiv.symm_apply_apply]
            obtain ⟨S', hS'⟩ := exists_orthBlockEmbed_of_fix_single_zero hn1 hfix
            have hS_conj : S * Qu = Qu * orthBlockEmbed hn1 S' := by
              rw [hS']; group
            have hcomm : orthConjProj S ∘ φ = φ ∘ (S' * ·) := funext fun Q' ↦ by
              dsimp only [Function.comp_apply, φ]
              rw [← orthConjProj_mul, map_mul]
              congr 1
              calc S * (Qu * orthBlockEmbed hn1 Q' * Qu⁻¹)
                  = (S * Qu) * orthBlockEmbed hn1 Q' * Qu⁻¹ := by group
                _ = Qu * (orthBlockEmbed hn1 S' * orthBlockEmbed hn1 Q') * Qu⁻¹ := by
                    rw [hS_conj]; group
            rw [Measure.map_map (measurable_orthConjProj_right S) hφ_cont.measurable,
              hcomm, ← Measure.map_map hφ_cont.measurable (measurable_const_mul S'),
              map_mul_left_eq_self]
        dsimp only [G]
        rw [show (fun Q' ↦ K.projVol (orthConjProj (Qmap Q') (coordSubproj hjn_le F'))) =
          fun Q' ↦ K.projVol (φ Q') from funext fun Q' ↦ by rw [hφ_eq]]
        rw [grassmannRadonToOne_def, ← hmap_φ, integral_map hφ_cont.measurable.aemeasurable
          (continuous_projVol_right K).aestronglyMeasurable]
      rw [integral_congr_ae hinner, integral_const, probReal_univ, one_smul]
    rwa [hint_eval] at hlim_int
  have hderiv_RHS := (hasDerivWithinAt_mixedVolume_prefix_const j hj1 hjn_le K D).const_mul
    ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1)))
  have hfun_eq : (fun t : ℝ ↦ grassmannRadonToOne n j hj1 hjn_le (K + max t 0 • D).projVol u) =
      fun t : ℝ ↦ ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
        mixedVolume (fun r : Fin n ↦ if r.1 < j then K + max t 0 • D else D) :=
    funext fun t ↦ ih (K + max t 0 • D) u
  have hd_eq : (((j - 1 : ℕ) : ℝ) * unitBallVol (j - 1) / unitBallVol (j - 2)) *
        grassmannRadonToOne n (j - 1) (by omega) (by omega) K.projVol u =
      ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
        ((j : ℝ) * mixedVolume (fun r : Fin n ↦ if r.1 < j - 1 then K else D)) :=
    hderiv_LHS.derivWithin (uniqueDiffWithinAt_Ici 0) ▸
      (hfun_eq ▸ hderiv_RHS).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjm1_ne : ((j - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvol_jm1 : unitBallVol (j - 1) ≠ 0 := (unitBallVol_pos (j - 1)).ne'
  have hvol_jm2 : unitBallVol (j - 2) ≠ 0 := (unitBallVol_pos (j - 2)).ne'
  have hvol_nm1 : unitBallVol (n - 1) ≠ 0 := (unitBallVol_pos (n - 1)).ne'
  have hsub2 : j - 1 - 1 = j - 2 := by omega
  rw [hsub2]; field_simp [hj_ne, hjm1_ne, hvol_jm1, hvol_jm2, hvol_nm1] at hd_eq ⊢; linarith

/-- **Kubota's projection formula**: for `2 ≤ n`, `1 ≤ j ≤ n - 1`, and every convex body `K` in
`EuclideanSpace ℝ (Fin n)`,
$$W_{n - j}(K) = \frac{\kappa_n}{\kappa_j} \int_{\mathrm{Gr}_{j, n}} \mathrm{vol}_j(K \mid E)\,
d\nu_{j, n}(E).$$ -/
theorem kubota_formula {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - j) K =
      (unitBallVol n / unitBallVol j) *
        ∫ P, K.projVol P ∂grassmannianMeasure n j (by omega) := by
  suffices h : ∀ d m : ℕ, n - 1 - m = d → ∀ hm1 : 1 ≤ m, ∀ _hmn : m ≤ n - 1,
      ∀ M : ConvexBody (EuclideanSpace ℝ (Fin n)),
      quermassintegralMixed (n - m) M =
        (unitBallVol n / unitBallVol m) *
          ∫ P, M.projVol P ∂grassmannianMeasure n m (by omega) from
    h (n - 1 - j) j rfl hj1 hjn K
  intro d; induction d with
  | zero =>
    intro m hd hm1 hmn M
    obtain rfl : m = n - 1 := by omega
    rw [show n - (n - 1) = 1 by omega]; exact kubota_formula_pred hn M
  | succ d ih =>
    intro m hd hm1 hmn M
    exact kubota_step (n := n) (j := m + 1) (by omega) (by omega)
      (ih (m + 1) (by omega) (by omega) (by omega)) M

/-- **Fiber Kubota formula**: for `2 ≤ n`, `1 ≤ j ≤ n - 1`, every convex body `K` in
`EuclideanSpace ℝ (Fin n)`, and every unit vector `u ∈ S^{n-1}`,
$$(R_{j, 1} \mathrm{vol}_j(K \mid \cdot))(u)
  = \frac{n \kappa_{j - 1}}{j \kappa_{n - 1}}\, V\bigl(K[j], D_u[n - j]\bigr).$$ -/
theorem fiber_kubota_formula {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n j hj1 (by omega) K.projVol u =
      ((n : ℝ) * unitBallVol (j - 1) / ((j : ℝ) * unitBallVol (n - 1))) *
        mixedVolume (fun r : Fin n ↦ if r.1 < j then K else orthDisk u.1) := by
  suffices h : ∀ d m : ℕ, n - 1 - m = d → ∀ hm1 : 1 ≤ m, ∀ _hmn : m ≤ n - 1,
      ∀ (M : ConvexBody (EuclideanSpace ℝ (Fin n)))
        (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      grassmannRadonToOne n m hm1 (by omega) M.projVol v =
        ((n : ℝ) * unitBallVol (m - 1) / ((m : ℝ) * unitBallVol (n - 1))) *
          mixedVolume (fun r : Fin n ↦ if r.1 < m then M else orthDisk v.1) from
    h (n - 1 - j) j rfl hj1 hjn K u
  intro d; induction d with
  | zero =>
    intro m hd hm1 hmn M v
    obtain rfl : m = n - 1 := by omega
    simpa [show n - 1 - 1 = n - 2 by omega] using fiber_kubota_formula_pred hn M v
  | succ d ih =>
    intro m hd hm1 hmn M v
    exact fiber_kubota_step (n := n) (j := m + 1) (by omega) (by omega)
      (ih (m + 1) (by omega) (by omega) (by omega)) M v

end KubotaFormulas

/-! ### Section 3: Concrete `[Nontrivial]` Witnesses in $\mathbb{R}^3$ -/

section Witnesses

/-- Concrete $\mathbb{R}^3$ witness for Kubota's formula (`n = 3, j = 2`): the average planar
projection area of `unitBall 3` equals $\pi$. -/
theorem kubota_formula_unitBall_three_two :
    ∫ P, (unitBall 3).projVol P ∂grassmannianMeasure 3 2 (by decide) = Real.pi := by
  have hk := kubota_formula (by decide : 2 ≤ 3) 2 (by decide) (by decide) (unitBall 3)
  rw [quermassintegralMixed_unitBall, unitBallVol_two] at hk
  have hpos : (0 : ℝ) < unitBallVol 3 := unitBallVol_pos 3
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  field_simp [hpos.ne', hpi.ne'] at hk; linarith

/-- Concrete $\mathbb{R}^3$ witness for the fiber Kubota formula (`n = 3, j = 2`): for every unit
vector `u ∈ S²`, $V(B_3[2], D_u) = \pi^2 / 3$. -/
theorem fiber_kubota_formula_unitBall_three_two
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mixedVolume (fun r : Fin 3 ↦ if r.1 < 2 then unitBall 3 else orthDisk u.1) =
      Real.pi ^ 2 / 3 := by
  have hfk := fiber_kubota_formula (by decide : 2 ≤ 3) 2 (by decide) (by decide) (unitBall 3) u
  have hproj : (unitBall 3).projVol =
      fun (_ : projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2) ↦ Real.pi := funext fun P ↦ by
    rw [unitBall_def, projVol_closedBall, unitBallVol_two, one_pow, mul_one]
  rw [hproj, grassmannRadonToOne_const, show (2 : ℕ) - 1 = 1 by decide,
    show (3 : ℕ) - 1 = 2 by decide, unitBallVol_one, unitBallVol_two] at hfk
  push_cast at hfk
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  field_simp [hpi.ne'] at hfk ⊢; linarith

end Witnesses

end ConvexBody
