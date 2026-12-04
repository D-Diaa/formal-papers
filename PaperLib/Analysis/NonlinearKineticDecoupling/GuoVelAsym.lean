module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPhaseL

/-!
# Orthogonality and Asymmetric $L^2_v$–$L^2_\nu$ Bilinear Bounds for $\Gamma_\theta$

1. Collision-invariant orthogonality $\int_{\mathbb{R}^d} \Gamma_\theta(A, B)(v)\,\psi_j(v)\,dv = 0$
   for radial cutoffs $\theta$ (`integral_guoGammaWith_mul_guoBasis`,
   `integral_guoGamma_mul_guoBasis`).
2. Asymmetric velocity-space bilinear bounds
   $\lvert \langle \Gamma_\theta(A, B), C \rangle \rvert \le K M_\theta
   (\lVert A \rVert_{L^2} \lVert B \rVert_\nu + \lVert A \rVert_\nu \lVert B \rVert_{L^2})
   \lVert C \rVert_\nu$
   for gain, loss, `guoGammaRawWith`, `guoGammaWith`, and `guoGamma`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Collision-Invariant Orthogonality for `guoGammaWith` -/

section GammaOrthogonality

private lemma elasticPostVel_swap_asym {d : ℕ} (v vStar uω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVel vStar v uω = elasticPostVelStar v vStar uω := by
  simp only [elasticPostVel_apply, elasticPostVelStar_apply, inner_sub_left]
  rw [← neg_sub (inner ℝ v uω) (inner ℝ vStar uω), neg_smul, sub_neg_eq_add]

private lemma elasticPostVelStar_swap_asym {d : ℕ} (v vStar uω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVelStar vStar v uω = elasticPostVel v vStar uω := by
  simp only [elasticPostVel_apply, elasticPostVelStar_apply, inner_sub_left]
  rw [← neg_sub (inner ℝ v uω) (inner ℝ vStar uω), neg_smul, ← sub_eq_add_neg]

private lemma guoBasis_eq_phi_mul_sqrt {d : ℕ} (j : Fin (d + 2)) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ w, guoBasis d j w = φ w * Real.sqrt (standardMaxwellian d w)) ∧
      (∀ v vStar uω : EuclideanSpace ℝ (Fin d), ‖uω‖ = 1 →
        φ (elasticPostVel v vStar uω) + φ (elasticPostVelStar v vStar uω) =
          φ v + φ vStar) := by
  refine ⟨fun w ↦
    if hj0 : j.1 = 0 then 1
    else if hjd : j.1 ≤ d then w ⟨j.1 - 1, by omega⟩
    else (‖w‖ ^ 2 - d) / Real.sqrt (2 * d), fun w ↦ ?_, fun v vStar uω hu ↦ ?_⟩
  · by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp [guoBasis_zero]
    · by_cases hjd : j.1 ≤ d
      · let i : Fin d := ⟨j.1 - 1, by omega⟩
        have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hce := guoBasis_coord i w
        rw [← hj_eq] at hce
        simp only [hj0, ↓reduceDIte, hjd]
        exact hce
      · have hjlt : (j : ℕ) < d + 2 := j.isLt
        have hj_eq : j = ⟨d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hee := guoBasis_energy d w
        rw [← hj_eq] at hee
        simp only [hj0, ↓reduceDIte, hjd]
        exact hee
  · dsimp only
    split_ifs with hj0 hjd
    · ring
    · have hadd : elasticPostVel v vStar uω + elasticPostVelStar v vStar uω = v + vStar := by
        simp [elasticPostVel_apply, elasticPostVelStar_apply]
      have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨j.1 - 1, by omega⟩) hadd
      simp only [PiLp.add_apply] at hi
      exact hi
    · have he := norm_sq_elasticPostVel_add_norm_sq v vStar hu
      have hsub : (‖elasticPostVel v vStar uω‖ ^ 2 - d) / Real.sqrt (2 * d) +
            (‖elasticPostVelStar v vStar uω‖ ^ 2 - d) / Real.sqrt (2 * d) =
          ((‖elasticPostVel v vStar uω‖ ^ 2 +
              ‖elasticPostVelStar v vStar uω‖ ^ 2) - 2 * d) / Real.sqrt (2 * d) := by ring
      rw [hsub, he]
      ring

private def swapTripleEquiv (d : ℕ) :
    ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) ≃ᵐ
    ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) where
  toFun q := ((q.1.2, q.1.1), q.2)
  invFun q := ((q.1.2, q.1.1), q.2)
  left_inv q := by ext <;> rfl
  right_inv q := by ext <;> rfl
  measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_fst) |>.prodMk measurable_snd
  measurable_invFun := (measurable_snd.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_fst) |>.prodMk measurable_snd

private lemma measurePreserving_swapTripleEquiv (d : ℕ) :
    MeasurePreserving (swapTripleEquiv d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  (Measure.measurePreserving_swap).prod (MeasurePreserving.id _)

private lemma integral_guoGammaRawWith_mul_guoBasis_eq_triple {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {C₁ : ℝ} (hf₁_m : Measurable fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d w))
    (hf₁_bd : ∀ w : EuclideanSpace ℝ (Fin d),
      |Real.sqrt (standardMaxwellian d w)| ≤ C₁ * qM d w)
    {X Y : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : guoNuMem d γ b X) (hY : guoNuMem d γ b Y) (j : Fin (d + 2))
    (hfg : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w))
        X Y q.1.1 (q.1.2, q.2) * guoBasis d j q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hfl : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w))
        X Y q.1.1 (q.1.2, q.2) * guoBasis d j q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, guoGammaRawWith d γ b θ X Y v * guoBasis d j v) =
      ∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        (velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w))
            X Y q.1.1 (q.1.2, q.2) * guoBasis d j q.1.1 -
          velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w))
            X Y q.1.1 (q.1.2, q.2) * guoBasis d j q.1.1)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let sM : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ Real.sqrt (standardMaxwellian d w)
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hae_g :=
    ae_integrable_velGainIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf₁_m hf₁_bd hX hY
  have hae_l :=
    ae_integrable_velLossIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf₁_m hf₁_bd hX hY
  have hae_v : (fun v ↦ guoGammaRawWith d γ b θ X Y v * guoBasis d j v) =ᵐ[volume]
      fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (velGainIntegrand d γ b θ sM X Y v p - velLossIntegrand d γ b θ sM X Y v p) *
          guoBasis d j v ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hae_g, hae_l] with v hvg hvl
    rw [integral_mul_const]
    congr 1
    have hsub_i : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velGainIntegrand d γ b θ sM X Y v p -
        velLossIntegrand d γ b θ sM X Y v p) (volume.prod (sphereSurfaceMeasure d)) :=
      hvg.sub hvl
    rw [guoGammaRawWith_def, integral_prod _ hsub_i]
    congr 1; ext vStar; congr 1; ext uω
    simp only [velGainIntegrand_def, velLossIntegrand_def, gradCutoffKernel_apply, sM]
    ring
  have hFG_sub : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      (velGainIntegrand d γ b θ sM X Y q.1.1 (q.1.2, q.2) -
        velLossIntegrand d γ b θ sM X Y q.1.1 (q.1.2, q.2)) * guoBasis d j q.1.1) μ :=
    (hfg.sub hfl).congr (.of_forall fun q ↦ by
      dsimp only [Pi.sub_apply, sM]; ring)
  have hsub_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (velGainIntegrand d γ b θ sM X Y r.1 r.2 -
        velLossIntegrand d γ b θ sM X Y r.1 r.2) * guoBasis d j r.1)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hFG_sub
  rw [integral_congr_ae hae_v, ← integral_prod _ hsub_assoc]
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp'
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ sM X Y q.1.1 (q.1.2, q.2) * guoBasis d j q.1.1 -
      velLossIntegrand d γ b θ sM X Y q.1.1 (q.1.2, q.2) * guoBasis d j q.1.1)
  refine Eq.trans ?_ hassoc
  congr 1; ext r
  rw [show MeasurableEquiv.prodAssoc.symm r = ((r.1, r.2.1), r.2.2) from rfl]
  ring

private noncomputable def swapAsymIntegrand (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ sM φ A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖q.1.1 - q.1.2‖ ^ γ *
    symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
    θ (q.1.1 - q.1.2) * sM q.1.1 * sM q.1.2 * (φ q.1.1 + φ q.1.2) *
    (A (elasticPostVel q.1.1 q.1.2 q.2) * B (elasticPostVelStar q.1.1 q.1.2 q.2) -
      A q.1.1 * B q.1.2)

private lemma guoGammaRawWith_swap_integrand_eq {d : ℕ} {γ : ℝ}
    {b : ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    (sM φ psi A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpsi : ∀ w, psi w = φ w * sM w)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    (velGainIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1 -
      velLossIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1) +
    (velGainIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
        ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
        psi (swapTripleEquiv d q).1.1 -
      velLossIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
        ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
        psi (swapTripleEquiv d q).1.1) =
    swapAsymIntegrand d γ b θ sM φ A B q := by
  dsimp only [swapTripleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    velGainIntegrand_def, velLossIntegrand_def, swapAsymIntegrand]
  have hnorm : ‖q.1.2 - q.1.1‖ = ‖q.1.1 - q.1.2‖ := norm_sub_rev q.1.2 q.1.1
  have hθ : θ (q.1.2 - q.1.1) = θ (q.1.1 - q.1.2) := hθ_rad _ _ hnorm
  have hinner : inner ℝ (q.1.2 - q.1.1) q.2 / ‖q.1.2 - q.1.1‖ =
      -(inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) := by
    rw [hnorm, ← neg_sub q.1.1 q.1.2, inner_neg_left, neg_div]
  have hb_eq : symCutoffProfile b (inner ℝ (q.1.2 - q.1.1) q.2 / ‖q.1.2 - q.1.1‖) =
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) := by
    rw [hinner, symCutoffProfile_neg]
  rw [hb_eq, hnorm, hθ, elasticPostVel_swap_asym q.1.1 q.1.2 q.2,
    elasticPostVelStar_swap_asym q.1.1 q.1.2 q.2, hpsi q.1.1, hpsi q.1.2]
  ring

private lemma guoGammaRawWith_swap_integrand_neg {d : ℕ} {γ : ℝ}
    {b : ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    (sM φ A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : ∀ v vStar u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      sM (elasticPostVel v vStar u) * sM (elasticPostVelStar v vStar u) = sM v * sM vStar)
    (hφ : ∀ v vStar u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      φ (elasticPostVel v vStar u) + φ (elasticPostVelStar v vStar u) = φ v + φ vStar)
    {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)}
    (hq : ‖q.2‖ = 1) :
    swapAsymIntegrand d γ b θ sM φ A B (elasticTripleMap d q) =
      -swapAsymIntegrand d γ b θ sM φ A B q := by
  dsimp only [swapAsymIntegrand]
  rw [elasticTripleMap_def]
  have hnorm : ‖elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2‖ =
      ‖q.1.1 - q.1.2‖ := norm_elasticPostVel_sub_eq q.1.1 q.1.2 hq
  have hθ : θ (elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2) =
      θ (q.1.1 - q.1.2) := hθ_rad _ _ hnorm
  have hinner := inner_elasticPostVel_sub_eq_neg q.1.1 q.1.2 hq
  have hb_eq : symCutoffProfile b
      (inner ℝ (elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2) q.2 /
        ‖elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2‖) =
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) := by
    rw [hnorm, hinner, neg_div, symCutoffProfile_neg]
  have hM_eq := hM q.1.1 q.1.2 q.2 hq
  have hφ_eq := hφ q.1.1 q.1.2 q.2 hq
  have hinv1 := elasticPostVel_involutive q.1.1 q.1.2 hq
  have hinv2 := elasticPostVelStar_involutive q.1.1 q.1.2 hq
  rw [hb_eq, hnorm, hθ, hφ_eq, hinv1, hinv2]
  have hassoc : ∀ a b₁ b₂ c d : ℝ, a * b₁ * b₂ * c * d = a * (b₁ * b₂) * c * d :=
    fun _ _ _ _ _ ↦ by ring
  rw [hassoc _ (sM (elasticPostVel q.1.1 q.1.2 q.2)), hM_eq]
  ring

private lemma integral_guoGammaRawWith_add_swap_aux {d : ℕ} {γ : ℝ}
    {b : ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    (sM φ psi A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpsi : ∀ w, psi w = φ w * sM w)
    (hM : ∀ v vStar u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      sM (elasticPostVel v vStar u) * sM (elasticPostVelStar v vStar u) = sM v * sM vStar)
    (hφ : ∀ v vStar u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      φ (elasticPostVel v vStar u) + φ (elasticPostVelStar v vStar u) = φ v + φ vStar)
    (hfgAB : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hflAB : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velLossIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hfgBA : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hflBA : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velLossIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      (velGainIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1 -
        velLossIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) +
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      (velGainIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1 -
        velLossIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = 0 := by
  have hIntAB : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1 -
        velLossIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hfgAB.sub hflAB).congr (.of_forall fun _ ↦ rfl)
  have hIntBA : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1 -
        velLossIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hfgBA.sub hflBA).congr (.of_forall fun _ ↦ rfl)
  have hBA_swap :
      (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        (velGainIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1 -
          velLossIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        (velGainIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
            ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
            psi (swapTripleEquiv d q).1.1 -
          velLossIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
            ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
            psi (swapTripleEquiv d q).1.1)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    rw [(measurePreserving_swapTripleEquiv d).integral_comp'
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        velGainIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1 -
          velLossIntegrand d γ b θ sM B A q.1.1 (q.1.2, q.2) * psi q.1.1)]
  rw [hBA_swap]
  have hIntBA_sw : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
          ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
          psi (swapTripleEquiv d q).1.1 -
        velLossIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
          ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
          psi (swapTripleEquiv d q).1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_swapTripleEquiv d).integrable_comp_emb
      (swapTripleEquiv d).measurableEmbedding).mpr hIntBA
  rw [← integral_add hIntAB hIntBA_sw]
  have hsum_eq :
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        (velGainIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1 -
          velLossIntegrand d γ b θ sM A B q.1.1 (q.1.2, q.2) * psi q.1.1) +
        (velGainIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
            ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
            psi (swapTripleEquiv d q).1.1 -
          velLossIntegrand d γ b θ sM B A (swapTripleEquiv d q).1.1
            ((swapTripleEquiv d q).1.2, (swapTripleEquiv d q).2) *
            psi (swapTripleEquiv d q).1.1)) =
      swapAsymIntegrand d γ b θ sM φ A B :=
    funext fun q ↦ guoGammaRawWith_swap_integrand_eq hθ_rad sM φ psi A B hpsi q
  rw [hsum_eq]
  have hae_sph : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hG_neg :
      (fun q ↦ swapAsymIntegrand d γ b θ sM φ A B (elasticTripleMap d q)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ -swapAsymIntegrand d γ b θ sM φ A B q := by
    filter_upwards [hae_sph] with q hq
    exact guoGammaRawWith_swap_integrand_neg hθ_rad sM φ A B hM hφ hq
  have hG_int : Integrable (swapAsymIntegrand d γ b θ sM φ A B)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hIntAB.add hIntBA_sw).congr (.of_forall fun q ↦ congrFun hsum_eq q)
  have hT := measurePreserving_elasticTripleMap d
  have hcomp :
      (∫ q, swapAsymIntegrand d γ b θ sM φ A B (elasticTripleMap d q)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, swapAsymIntegrand d γ b θ sM φ A B q
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    calc (∫ q, swapAsymIntegrand d γ b θ sM φ A B (elasticTripleMap d q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
        = ∫ y, swapAsymIntegrand d γ b θ sM φ A B y ∂Measure.map (elasticTripleMap d)
            ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          (integral_map hT.measurable.aemeasurable
            (by rw [hT.map_eq]; exact hG_int.aestronglyMeasurable)).symm
      _ = ∫ q, swapAsymIntegrand d γ b θ sM φ A B q
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hT.map_eq]
  have hint_neg :
      (∫ q, swapAsymIntegrand d γ b θ sM φ A B q
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      -(∫ q, swapAsymIntegrand d γ b θ sM φ A B q
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) := by
    nth_rw 1 [← hcomp]
    rw [integral_congr_ae hG_neg, integral_neg]
  linarith

lemma integral_guoGammaRawWith_add_swap_mul_guoBasis {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : guoNuMem d γ b A) (hB : guoNuMem d γ b B) (j : Fin (d + 2)) :
    (∫ v, guoGammaRawWith d γ b θ A B v * guoBasis d j v) +
      (∫ v, guoGammaRawWith d γ b θ B A v * guoBasis d j v) = 0 := by
  have hj := guoNuMem_guoBasis hd hγ₀ hγ₁ hb j
  obtain ⟨_, _, hbd1⟩ := exists_velGain_triple_const hd hγ₀ hγ₁ hb
  obtain ⟨_, _, hbd2⟩ := exists_velLoss_triple_const hd hγ₀ hγ₁ hb
  have hf1_qm := hasQMDecay_sqrt_standardMaxwellian d
  have hf1_m : Measurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d w)) :=
    hf1_qm.1.continuous.measurable
  obtain ⟨C₁, _, hf1_bd0⟩ := hf1_qm.2 0
  have hf1_bd : ∀ w : EuclideanSpace ℝ (Fin d),
      |Real.sqrt (standardMaxwellian d w)| ≤ C₁ * qM d w :=
    fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hf1_bd0 w
  have hfgAB := (hbd1 hθ_m hθ_bd hf1_m hf1_bd hA hB hj).1
  have hflAB := (hbd2 hθ_m hθ_bd hf1_m hf1_bd hA hB hj).1
  have hfgBA := (hbd1 hθ_m hθ_bd hf1_m hf1_bd hB hA hj).1
  have hflBA := (hbd2 hθ_m hθ_bd hf1_m hf1_bd hB hA hj).1
  rw [integral_guoGammaRawWith_mul_guoBasis_eq_triple hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd
      hA hB j hfgAB hflAB,
    integral_guoGammaRawWith_mul_guoBasis_eq_triple hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd
      hB hA j hfgBA hflBA]
  obtain ⟨φ, hφ_eq, hφ_inv⟩ := guoBasis_eq_phi_mul_sqrt j
  exact integral_guoGammaRawWith_add_swap_aux hθ_rad
    (fun w ↦ Real.sqrt (standardMaxwellian d w)) φ (guoBasis d j) A B hφ_eq
    (fun v vStar _ hu ↦ sqrt_standardMaxwellian_mul_elasticPostVel v vStar hu)
    hφ_inv hfgAB hflAB hfgBA hflBA

lemma integral_guoGammaWith_mul_guoBasis {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : guoNuMem d γ b A) (hB : guoNuMem d γ b B) (j : Fin (d + 2)) :
    (∫ v, guoGammaWith d γ b θ A B v * guoBasis d j v) = 0 := by
  have hj := guoNuMem_guoBasis hd hγ₀ hγ₁ hb j
  obtain ⟨_, _, hbd⟩ := exists_vel_guoGammaRawWith_bilinear_const hd hγ₀ hγ₁ hb
  have hInt1 := (hbd hθ_m hθ_bd hA hB hj).1
  have hInt2 := (hbd hθ_m hθ_bd hB hA hj).1
  have heq : (fun v ↦ guoGammaWith d γ b θ A B v * guoBasis d j v) =
      fun v ↦ (1 / 2 : ℝ) * (guoGammaRawWith d γ b θ A B v * guoBasis d j v +
        guoGammaRawWith d γ b θ B A v * guoBasis d j v) := by
    ext v; rw [guoGammaWith_def]; ring
  rw [heq, integral_const_mul, integral_add hInt1 hInt2,
    integral_guoGammaRawWith_add_swap_mul_guoBasis hd hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad hA hB j,
    mul_zero]

lemma integral_guoGamma_mul_guoBasis {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : guoNuMem d γ b A) (hB : guoNuMem d γ b B) (j : Fin (d + 2)) :
    (∫ v, guoGamma d γ b A B v * guoBasis d j v) = 0 := by
  have heq : (fun v ↦ guoGamma d γ b A B v * guoBasis d j v) =
      fun v ↦ guoGammaWith d γ b (fun _ ↦ 1) A B v * guoBasis d j v := by
    ext v; rw [guoGammaWith_one]
  rw [heq]
  exact integral_guoGammaWith_mul_guoBasis hd hγ₀ hγ₁ hb measurable_const
    (Mθ := 1) (fun _ ↦ by norm_num) (fun _ _ _ ↦ rfl) hA hB j

end GammaOrthogonality

/-! ### Section 2: Asymmetric $L^2_v$–$L^2_\nu$ Bilinear Bounds -/

section AsymmetricVelBounds

private lemma triple_symCutoff_elastic_cs_asym {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {P₁ P₂ Q₁ Q₂ A B C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP₁_m : Measurable P₁) (hP₂_m : Measurable P₂)
    (hQ₁_m : Measurable Q₁) (hQ₂_m : Measurable Q₂)
    (hP₁_nn : ∀ v, 0 ≤ P₁ v) (hP₂_nn : ∀ v, 0 ≤ P₂ v)
    (hQ₁_nn : ∀ v, 0 ≤ Q₁ v) (hQ₂_nn : ∀ v, 0 ≤ Q₂ v)
    (hA_m : AEStronglyMeasurable A volume) (hB_m : AEStronglyMeasurable B volume)
    (hC_m : AEStronglyMeasurable C volume)
    (hPA : Integrable (fun v ↦ P₁ v * (A v) ^ 2) volume)
    (hPB : Integrable (fun v ↦ P₂ v * (B v) ^ 2) volume)
    (hQC : Integrable (fun v ↦ Q₁ v * (C v) ^ 2) volume)
    (hQ₂ : Integrable Q₂ volume) :
    let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
          |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
        (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
          |B (elasticPostVelStar q.1.1 q.1.2 q.2)|) *
        (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
    Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      gradCutoffConst d b *
        Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
        Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
        Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
        Real.sqrt (∫ v, Q₂ v) := by
  intro F
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  let Lf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
        |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
      (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
        |B (elasticPostVelStar q.1.1 q.1.2 q.2)|)
  let Rf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
  have hLf_sq : (fun q ↦ (Lf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (P₁ (elasticPostVel q.1.1 q.1.2 q.2) *
          (A (elasticPostVel q.1.1 q.1.2 q.2)) ^ 2) *
        (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2) *
          (B (elasticPostVelStar q.1.1 q.1.2 q.2)) ^ 2) := by
    ext q; dsimp only [Lf]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hP₁_nn _), Real.sq_sqrt (hP₂_nn _), sq_abs, sq_abs]
  have hRf_sq : (fun q ↦ (Rf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Q₁ q.1.1 * (C q.1.1) ^ 2) * Q₂ q.1.2 := by
    ext q; dsimp only [Rf]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hQ₁_nn _), Real.sq_sqrt (hQ₂_nn _), sq_abs]
    ring
  have hPA_nonneg : ∀ v, 0 ≤ P₁ v * (A v) ^ 2 :=
    fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _)
  have hPB_nonneg : ∀ v, 0 ≤ P₂ v * (B v) ^ 2 :=
    fun v ↦ mul_nonneg (hP₂_nn v) (sq_nonneg _)
  let gA := fun v ↦ P₁ v * (A v) ^ 2
  let gB := fun v ↦ P₂ v * (B v) ^ 2
  have hgA_m : AEStronglyMeasurable gA volume := hP₁_m.aestronglyMeasurable.mul (hA_m.pow 2)
  have hgB_m : AEStronglyMeasurable gB volume := hP₂_m.aestronglyMeasurable.mul (hB_m.pow 2)
  let gA₀ := fun v ↦ max 0 (hgA_m.mk gA v)
  let gB₀ := fun v ↦ max 0 (hgB_m.mk gB v)
  have hgA_ae : gA =ᵐ[volume] gA₀ :=
    hgA_m.ae_eq_mk.mono fun v hv ↦ by dsimp only [gA₀]; rw [← hv, max_eq_right (hPA_nonneg v)]
  have hgB_ae : gB =ᵐ[volume] gB₀ :=
    hgB_m.ae_eq_mk.mono fun v hv ↦ by dsimp only [gB₀]; rw [← hv, max_eq_right (hPB_nonneg v)]
  obtain ⟨hL₀_int, hL₀_eq⟩ := integral_triple_symCutoff_elastic_mul hd hb
    (measurable_const.max hgA_m.stronglyMeasurable_mk.measurable)
    (measurable_const.max hgB_m.stronglyMeasurable_mk.measurable)
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) (hPA.congr hgA_ae) (hPB.congr hgB_ae)
  have hL_ae : (fun q ↦ (Lf q) ^ 2) =ᵐ[μ] fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        gA₀ (elasticPostVel q.1.1 q.1.2 q.2) * gB₀ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
    have hq1 : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ gA p.1)
        =ᵐ[volume.prod volume] fun p ↦ gA₀ p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae_eq_comp hgA_ae
    have hq2 : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ gB p.2)
        =ᵐ[volume.prod volume] fun p ↦ gB₀ p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae_eq_comp hgB_ae
    have h1t : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ gA q.1.1) =ᵐ[μ] fun q ↦ gA₀ q.1.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
        (ν := sphereSurfaceMeasure d)).ae_eq_comp hq1
    have h2t : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ gB q.1.2) =ᵐ[μ] fun q ↦ gB₀ q.1.2 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
        (ν := sphereSurfaceMeasure d)).ae_eq_comp hq2
    have h1 := (measurePreserving_elasticTripleMap d).quasiMeasurePreserving.ae_eq_comp h1t
    have h2 := (measurePreserving_elasticTripleMap d).quasiMeasurePreserving.ae_eq_comp h2t
    filter_upwards [h1, h2] with q hq1' hq2'
    rw [congrFun hLf_sq q]
    dsimp only [Function.comp_def, gA, gB, elasticTripleMap_def] at hq1' hq2' ⊢
    rw [hq1', hq2']
  have hLf2_int : Integrable (fun q ↦ (Lf q) ^ 2) μ := hL₀_int.congr hL_ae.symm
  have hLf2_eq : (∫ q, (Lf q) ^ 2 ∂μ) = gradCutoffConst d b * (∫ v, P₁ v * (A v) ^ 2) *
      (∫ v, P₂ v * (B v) ^ 2) := by
    rw [integral_congr_ae hL_ae, hL₀_eq, integral_congr_ae hgA_ae, integral_congr_ae hgB_ae]
  let gC := fun v ↦ Q₁ v * (C v) ^ 2
  have hgC_m : AEStronglyMeasurable gC volume := hQ₁_m.aestronglyMeasurable.mul (hC_m.pow 2)
  have hgQ_m : AEStronglyMeasurable Q₂ volume := hQ₂_m.aestronglyMeasurable
  let gC₀ := fun v ↦ max 0 (hgC_m.mk gC v)
  let gQ₀ := fun v ↦ max 0 (hgQ_m.mk Q₂ v)
  have hgC_ae : gC =ᵐ[volume] gC₀ :=
    hgC_m.ae_eq_mk.mono fun v hv ↦ by
      dsimp only [gC₀]; rw [← hv, max_eq_right (mul_nonneg (hQ₁_nn v) (sq_nonneg _))]
  have hgQ_ae : Q₂ =ᵐ[volume] gQ₀ :=
    hgQ_m.ae_eq_mk.mono fun v hv ↦ by
      dsimp only [gQ₀]; rw [← hv, max_eq_right (hQ₂_nn v)]
  obtain ⟨hR₀_int, hR₀_eq⟩ := integral_triple_symCutoff_mul hd hb
    (measurable_const.max hgC_m.stronglyMeasurable_mk.measurable)
    (measurable_const.max hgQ_m.stronglyMeasurable_mk.measurable)
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) (hQC.congr hgC_ae) (hQ₂.congr hgQ_ae)
  have hR_ae : (fun q ↦ (Rf q) ^ 2) =ᵐ[μ] fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        gC₀ q.1.1 * gQ₀ q.1.2 := by
    have hq1 : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.prod volume, gC p.1 = gC₀ p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hgC_ae
    have hq2 : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.prod volume, Q₂ p.2 = gQ₀ p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hgQ_ae
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
      (ν := sphereSurfaceMeasure d)).ae hq1
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
      (ν := sphereSurfaceMeasure d)).ae hq2
    filter_upwards [h1, h2] with q hq1' hq2'
    rw [congrFun hRf_sq q]; dsimp only [gC] at hq1' ⊢; rw [hq1', hq2']
  have hRf2_int : Integrable (fun q ↦ (Rf q) ^ 2) μ := hR₀_int.congr hR_ae.symm
  have hRf2_eq : (∫ q, (Rf q) ^ 2 ∂μ) = gradCutoffConst d b * (∫ v, Q₁ v * (C v) ^ 2) *
      (∫ v, Q₂ v) := by
    rw [integral_congr_ae hR_ae, hR₀_eq, integral_congr_ae hgC_ae, integral_congr_ae hgQ_ae]
  have hsub_c : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
    (continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)
  have hm_k : AEStronglyMeasurable (fun q :
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (symCutoffProfile b
        (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))) μ :=
    (Real.continuous_sqrt.measurable.comp ((measurable_symCutoffProfile b).comp
      ((continuous_inner.measurable.comp (hsub_c.measurable.prodMk measurable_snd)).div
        (continuous_norm.comp hsub_c).measurable))).aestronglyMeasurable
  have hLf_m : AEStronglyMeasurable Lf μ :=
    (hm_k.mul (aestronglyMeasurable_elasticPostVel_triple
      ((Real.continuous_sqrt.measurable.comp hP₁_m).aestronglyMeasurable.mul hA_m.norm))).mul
      (aestronglyMeasurable_elasticPostVelStar_triple
        ((Real.continuous_sqrt.measurable.comp hP₂_m).aestronglyMeasurable.mul hB_m.norm))
  have hRf_m : AEStronglyMeasurable Rf μ :=
    hm_k.mul (((((Real.continuous_sqrt.measurable.comp hQ₁_m).aestronglyMeasurable.mul
      hC_m.norm).comp_fst).comp_fst).mul
      (((Real.continuous_sqrt.measurable.comp hQ₂_m).aestronglyMeasurable.comp_snd).comp_fst))
  have hF_eq : F = fun q ↦ Lf q * Rf q := by
    ext q; dsimp only [F, Lf, Rf]
    have hmul := Real.mul_self_sqrt (symCutoffProfile_nonneg b
      (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))
    calc symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          (Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
            |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
          (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
            |B (elasticPostVelStar q.1.1 q.1.2 q.2)|) *
          (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
        = (Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
            Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))) *
          ((Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
              |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
            (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
              |B (elasticPostVelStar q.1.1 q.1.2 q.2)|) *
            (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))) := by rw [hmul]; ring
      _ = Lf q * Rf q := by dsimp only [Lf, Rf]; ring
  have hF_int : Integrable F μ :=
    hF_eq ▸ integrable_mul_of_sq_integrable hLf_m hRf_m hLf2_int hRf2_int
  refine ⟨hF_int, ?_⟩
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt hLf2_int hRf2_int (hF_eq ▸ hF_int))
  rw [← hF_eq, hLf2_eq, hRf2_eq] at hcs
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have h1_nn : 0 ≤ ∫ v, P₁ v * (A v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ v, Q₁ v * (C v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hQ₁_nn v) (sq_nonneg _)
  rw [Real.sqrt_mul (mul_nonneg hcb_nn h1_nn), Real.sqrt_mul hcb_nn,
    Real.sqrt_mul (mul_nonneg hcb_nn h3_nn), Real.sqrt_mul hcb_nn] at hcs
  refine hcs.trans_eq ?_
  calc (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
          Real.sqrt (∫ v, P₂ v * (B v) ^ 2)) *
        (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
          Real.sqrt (∫ v, Q₂ v))
      = (Real.sqrt (gradCutoffConst d b) * Real.sqrt (gradCutoffConst d b)) *
          Real.sqrt (∫ v, P₁ v * (A v) ^ 2) * Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
          Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) * Real.sqrt (∫ v, Q₂ v) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hcb_nn]

private lemma triple_symCutoff_direct_cs_asym {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {P₁ P₂ Q₁ Q₂ A B C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP₁_m : Measurable P₁) (hP₂_m : Measurable P₂)
    (hQ₁_m : Measurable Q₁) (hQ₂_m : Measurable Q₂)
    (hP₁_nn : ∀ v, 0 ≤ P₁ v) (hP₂_nn : ∀ v, 0 ≤ P₂ v)
    (hQ₁_nn : ∀ v, 0 ≤ Q₁ v) (hQ₂_nn : ∀ v, 0 ≤ Q₂ v)
    (hA_m : AEStronglyMeasurable A volume) (hB_m : AEStronglyMeasurable B volume)
    (hC_m : AEStronglyMeasurable C volume)
    (hPA : Integrable (fun v ↦ P₁ v * (A v) ^ 2) volume)
    (hPB : Integrable (fun v ↦ P₂ v * (B v) ^ 2) volume)
    (hQC : Integrable (fun v ↦ Q₁ v * (C v) ^ 2) volume)
    (hQ₂ : Integrable Q₂ volume) :
    let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Real.sqrt (P₁ q.1.1) * |A q.1.1|) *
        (Real.sqrt (P₂ q.1.2) * |B q.1.2|) *
        (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
    Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      gradCutoffConst d b *
        Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
        Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
        Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
        Real.sqrt (∫ v, Q₂ v) := by
  intro F
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  let Lf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (P₁ q.1.1) * |A q.1.1|) * (Real.sqrt (P₂ q.1.2) * |B q.1.2|)
  let Rf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
  have hLf_sq : (fun q ↦ (Lf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (P₁ q.1.1 * (A q.1.1) ^ 2) * (P₂ q.1.2 * (B q.1.2) ^ 2) := by
    ext q; dsimp only [Lf]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hP₁_nn _), Real.sq_sqrt (hP₂_nn _), sq_abs, sq_abs]
  have hRf_sq : (fun q ↦ (Rf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Q₁ q.1.1 * (C q.1.1) ^ 2) * Q₂ q.1.2 := by
    ext q; dsimp only [Rf]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hQ₁_nn _), Real.sq_sqrt (hQ₂_nn _), sq_abs]
    ring
  let gA := fun v ↦ P₁ v * (A v) ^ 2
  let gB := fun v ↦ P₂ v * (B v) ^ 2
  have hgA_m : AEStronglyMeasurable gA volume := hP₁_m.aestronglyMeasurable.mul (hA_m.pow 2)
  have hgB_m : AEStronglyMeasurable gB volume := hP₂_m.aestronglyMeasurable.mul (hB_m.pow 2)
  let gA₀ := fun v ↦ max 0 (hgA_m.mk gA v)
  let gB₀ := fun v ↦ max 0 (hgB_m.mk gB v)
  have hgA_ae : gA =ᵐ[volume] gA₀ :=
    hgA_m.ae_eq_mk.mono fun v hv ↦ by
      dsimp only [gA₀]; rw [← hv, max_eq_right (mul_nonneg (hP₁_nn v) (sq_nonneg _))]
  have hgB_ae : gB =ᵐ[volume] gB₀ :=
    hgB_m.ae_eq_mk.mono fun v hv ↦ by
      dsimp only [gB₀]; rw [← hv, max_eq_right (mul_nonneg (hP₂_nn v) (sq_nonneg _))]
  obtain ⟨hL₀_int, hL₀_eq⟩ := integral_triple_symCutoff_mul hd hb
    (measurable_const.max hgA_m.stronglyMeasurable_mk.measurable)
    (measurable_const.max hgB_m.stronglyMeasurable_mk.measurable)
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) (hPA.congr hgA_ae) (hPB.congr hgB_ae)
  have hL_ae : (fun q ↦ (Lf q) ^ 2) =ᵐ[μ] fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        gA₀ q.1.1 * gB₀ q.1.2 := by
    have hq1 : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.prod volume, gA p.1 = gA₀ p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hgA_ae
    have hq2 : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.prod volume, gB p.2 = gB₀ p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hgB_ae
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
      (ν := sphereSurfaceMeasure d)).ae hq1
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
      (ν := sphereSurfaceMeasure d)).ae hq2
    filter_upwards [h1, h2] with q hq1' hq2'
    rw [congrFun hLf_sq q]; dsimp only [gA, gB] at hq1' hq2' ⊢; rw [hq1', hq2']
  have hLf2_int : Integrable (fun q ↦ (Lf q) ^ 2) μ := hL₀_int.congr hL_ae.symm
  have hLf2_eq : (∫ q, (Lf q) ^ 2 ∂μ) = gradCutoffConst d b * (∫ v, P₁ v * (A v) ^ 2) *
      (∫ v, P₂ v * (B v) ^ 2) := by
    rw [integral_congr_ae hL_ae, hL₀_eq, integral_congr_ae hgA_ae, integral_congr_ae hgB_ae]
  let gC := fun v ↦ Q₁ v * (C v) ^ 2
  have hgC_m : AEStronglyMeasurable gC volume := hQ₁_m.aestronglyMeasurable.mul (hC_m.pow 2)
  have hgQ_m : AEStronglyMeasurable Q₂ volume := hQ₂_m.aestronglyMeasurable
  let gC₀ := fun v ↦ max 0 (hgC_m.mk gC v)
  let gQ₀ := fun v ↦ max 0 (hgQ_m.mk Q₂ v)
  have hgC_ae : gC =ᵐ[volume] gC₀ :=
    hgC_m.ae_eq_mk.mono fun v hv ↦ by
      dsimp only [gC₀]; rw [← hv, max_eq_right (mul_nonneg (hQ₁_nn v) (sq_nonneg _))]
  have hgQ_ae : Q₂ =ᵐ[volume] gQ₀ :=
    hgQ_m.ae_eq_mk.mono fun v hv ↦ by
      dsimp only [gQ₀]; rw [← hv, max_eq_right (hQ₂_nn v)]
  obtain ⟨hR₀_int, hR₀_eq⟩ := integral_triple_symCutoff_mul hd hb
    (measurable_const.max hgC_m.stronglyMeasurable_mk.measurable)
    (measurable_const.max hgQ_m.stronglyMeasurable_mk.measurable)
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) (hQC.congr hgC_ae) (hQ₂.congr hgQ_ae)
  have hR_ae : (fun q ↦ (Rf q) ^ 2) =ᵐ[μ] fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        gC₀ q.1.1 * gQ₀ q.1.2 := by
    have hq1 : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.prod volume, gC p.1 = gC₀ p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hgC_ae
    have hq2 : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.prod volume, Q₂ p.2 = gQ₀ p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hgQ_ae
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
      (ν := sphereSurfaceMeasure d)).ae hq1
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := volume.prod volume)
      (ν := sphereSurfaceMeasure d)).ae hq2
    filter_upwards [h1, h2] with q hq1' hq2'
    rw [congrFun hRf_sq q]; dsimp only [gC] at hq1' ⊢; rw [hq1', hq2']
  have hRf2_int : Integrable (fun q ↦ (Rf q) ^ 2) μ := hR₀_int.congr hR_ae.symm
  have hRf2_eq : (∫ q, (Rf q) ^ 2 ∂μ) = gradCutoffConst d b * (∫ v, Q₁ v * (C v) ^ 2) *
      (∫ v, Q₂ v) := by
    rw [integral_congr_ae hR_ae, hR₀_eq, integral_congr_ae hgC_ae, integral_congr_ae hgQ_ae]
  have hsub_c : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
    (continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)
  have hm_k : AEStronglyMeasurable (fun q :
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (symCutoffProfile b
        (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))) μ :=
    (Real.continuous_sqrt.measurable.comp ((measurable_symCutoffProfile b).comp
      ((continuous_inner.measurable.comp (hsub_c.measurable.prodMk measurable_snd)).div
        (continuous_norm.comp hsub_c).measurable))).aestronglyMeasurable
  have hLf_m : AEStronglyMeasurable Lf μ :=
    (hm_k.mul ((((Real.continuous_sqrt.measurable.comp hP₁_m).aestronglyMeasurable.mul
      hA_m.norm).comp_fst).comp_fst)).mul
      ((((Real.continuous_sqrt.measurable.comp hP₂_m).aestronglyMeasurable.mul
        hB_m.norm).comp_snd).comp_fst)
  have hRf_m : AEStronglyMeasurable Rf μ :=
    hm_k.mul (((((Real.continuous_sqrt.measurable.comp hQ₁_m).aestronglyMeasurable.mul
      hC_m.norm).comp_fst).comp_fst).mul
      (((Real.continuous_sqrt.measurable.comp hQ₂_m).aestronglyMeasurable.comp_snd).comp_fst))
  have hF_eq : F = fun q ↦ Lf q * Rf q := by
    ext q; dsimp only [F, Lf, Rf]
    have hmul := Real.mul_self_sqrt (symCutoffProfile_nonneg b
      (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))
    calc symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          (Real.sqrt (P₁ q.1.1) * |A q.1.1|) *
          (Real.sqrt (P₂ q.1.2) * |B q.1.2|) *
          (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
        = (Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
            Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))) *
          ((Real.sqrt (P₁ q.1.1) * |A q.1.1|) * (Real.sqrt (P₂ q.1.2) * |B q.1.2|) *
            (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))) := by rw [hmul]; ring
      _ = Lf q * Rf q := by dsimp only [Lf, Rf]; ring
  have hF_int : Integrable F μ :=
    hF_eq ▸ integrable_mul_of_sq_integrable hLf_m hRf_m hLf2_int hRf2_int
  refine ⟨hF_int, ?_⟩
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt hLf2_int hRf2_int (hF_eq ▸ hF_int))
  rw [← hF_eq, hLf2_eq, hRf2_eq] at hcs
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have h1_nn : 0 ≤ ∫ v, P₁ v * (A v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ v, Q₁ v * (C v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hQ₁_nn v) (sq_nonneg _)
  rw [Real.sqrt_mul (mul_nonneg hcb_nn h1_nn), Real.sqrt_mul hcb_nn,
    Real.sqrt_mul (mul_nonneg hcb_nn h3_nn), Real.sqrt_mul hcb_nn] at hcs
  refine hcs.trans_eq ?_
  calc (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
          Real.sqrt (∫ v, P₂ v * (B v) ^ 2)) *
        (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
          Real.sqrt (∫ v, Q₂ v))
      = (Real.sqrt (gradCutoffConst d b) * Real.sqrt (gradCutoffConst d b)) *
          Real.sqrt (∫ v, P₁ v * (A v) ^ 2) * Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
          Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) * Real.sqrt (∫ v, Q₂ v) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hcb_nn]

private lemma vel_asym_cs_combine {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (_hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {A B C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hAg_le : (∫ v, ‖v‖ ^ γ * (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A)
    (hBg_le : (∫ v, ‖v‖ ^ γ * (B v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b B)
    (hCg_le : (∫ v, ‖v‖ ^ γ * (C v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b C)
    (hC0_le : (∫ v, (C v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b C)
    {T₁ T₂ T₃ T₄ : ℝ}
    (hT1 : T₁ ≤ gradCutoffConst d b * Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) * Real.sqrt (∫ v, qM d v))
    (hT2 : T₂ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) * Real.sqrt (∫ v, qM d v))
    (hT3 : T₃ ≤ gradCutoffConst d b * Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) * Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v))
    (hT4 : T₄ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) * Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v)) :
    T₁ + T₂ + T₃ + T₄ ≤
      (gradCutoffConst d b * ν₀⁻¹ *
        (Real.sqrt (∫ v, qM d v) + Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v))) *
      (Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) +
        Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2)) *
      Real.sqrt (guoNuNormSq d γ b C) := by
  have hp : 0 ≤ ν₀⁻¹ := inv_nonneg.mpr hν₀.le
  have hsq_inv : Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹ = ν₀⁻¹ := Real.mul_self_sqrt hp
  have hsqA : Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) ≤
      Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b A) := by
    rw [← Real.sqrt_mul hp]; exact Real.sqrt_le_sqrt hAg_le
  have hsqB : Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) ≤
      Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b B) := by
    rw [← Real.sqrt_mul hp]; exact Real.sqrt_le_sqrt hBg_le
  have hsqC : Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) ≤
      Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C) := by
    rw [← Real.sqrt_mul hp]; exact Real.sqrt_le_sqrt hCg_le
  have hsqC0 : Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) ≤
      Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C) := by
    rw [← Real.sqrt_mul hp]; simpa only [one_mul] using Real.sqrt_le_sqrt hC0_le
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have hA0_eq : Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) = Real.sqrt (∫ v, (A v) ^ 2) := by
    simp only [one_mul]
  have hB0_eq : Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) = Real.sqrt (∫ v, (B v) ^ 2) := by
    simp only [one_mul]
  let Iq : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), qM d v
  let Iqg : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ γ * qM d v
  have h1' : T₁ ≤ gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iq *
      Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2) *
      Real.sqrt (guoNuNormSq d γ b C) := by
    calc T₁ ≤ gradCutoffConst d b * Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) *
          Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) *
          Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) * Real.sqrt Iq := hT1
      _ ≤ gradCutoffConst d b * (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b A)) *
          Real.sqrt (∫ v, (B v) ^ 2) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C)) * Real.sqrt Iq := by
          rw [hB0_eq]; gcongr
      _ = gradCutoffConst d b * (Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹) * Real.sqrt Iq *
            Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2) *
            Real.sqrt (guoNuNormSq d γ b C) := by ring
      _ = _ := by rw [hsq_inv]
  have h2' : T₂ ≤ gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iq *
      Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) *
      Real.sqrt (guoNuNormSq d γ b C) := by
    calc T₂ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) *
          Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) *
          Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) * Real.sqrt Iq := hT2
      _ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (A v) ^ 2) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b B)) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C)) * Real.sqrt Iq := by
          rw [hA0_eq]; gcongr
      _ = gradCutoffConst d b * (Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹) * Real.sqrt Iq *
            Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) *
            Real.sqrt (guoNuNormSq d γ b C) := by ring
      _ = _ := by rw [hsq_inv]
  have h3' : T₃ ≤ gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iqg *
      Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2) *
      Real.sqrt (guoNuNormSq d γ b C) := by
    calc T₃ ≤ gradCutoffConst d b * Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) *
          Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) *
          Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) * Real.sqrt Iqg := hT3
      _ ≤ gradCutoffConst d b * (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b A)) *
          Real.sqrt (∫ v, (B v) ^ 2) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C)) * Real.sqrt Iqg := by
          rw [hB0_eq]; gcongr
      _ = gradCutoffConst d b * (Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹) * Real.sqrt Iqg *
            Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2) *
            Real.sqrt (guoNuNormSq d γ b C) := by ring
      _ = _ := by rw [hsq_inv]
  have h4' : T₄ ≤ gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iqg *
      Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) *
      Real.sqrt (guoNuNormSq d γ b C) := by
    calc T₄ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) *
          Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) *
          Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) * Real.sqrt Iqg := hT4
      _ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (A v) ^ 2) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b B)) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C)) * Real.sqrt Iqg := by
          rw [hA0_eq]; gcongr
      _ = gradCutoffConst d b * (Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹) * Real.sqrt Iqg *
            Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) *
            Real.sqrt (guoNuNormSq d γ b C) := by ring
      _ = _ := by rw [hsq_inv]
  calc T₁ + T₂ + T₃ + T₄
      ≤ (gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iq *
          Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2) *
          Real.sqrt (guoNuNormSq d γ b C)) +
        (gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iq *
          Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) *
          Real.sqrt (guoNuNormSq d γ b C)) +
        (gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iqg *
          Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2) *
          Real.sqrt (guoNuNormSq d γ b C)) +
        (gradCutoffConst d b * ν₀⁻¹ * Real.sqrt Iqg *
          Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) *
          Real.sqrt (guoNuNormSq d γ b C)) :=
        add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
    _ = _ := by dsimp only [Iq, Iqg]; ring

private lemma rpow_half_sq_eq_asym {d : ℕ} {γ : ℝ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ γ = Real.sqrt (‖z‖ ^ γ) * Real.sqrt (‖z‖ ^ γ) :=
  (Real.mul_self_sqrt (Real.rpow_nonneg (norm_nonneg z) γ)).symm

private lemma rpow_half_eq_sqrt_asym {d : ℕ} {γ : ℝ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ (γ / 2) = Real.sqrt (‖u‖ ^ γ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), mul_comm γ (1 / 2),
    one_div, div_eq_mul_inv, mul_comm]

private lemma integrable_abs_le_const_mul_add4_asym {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : α → ℝ} (hG_int : Integrable G μ) {c : ℝ}
    {f₁ f₂ f₃ f₄ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (hle : ∀ᵐ x ∂μ, |G x| ≤ c * (f₁ x + f₂ x + f₃ x + f₄ x)) :
    (∫ x, |G x| ∂μ) ≤
      c * ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) +
        (∫ x, f₃ x ∂μ) + ∫ x, f₄ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  have hMaj : Integrable (fun x ↦ c * (f₁ x + f₂ x + f₃ x + f₄ x)) μ :=
    (h123.add h₄).const_mul c
  refine (integral_mono_ae hG_int.abs hMaj hle).trans_eq ?_
  rw [integral_const_mul, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma triple_abs_to_bilinear_asym {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hInt : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ F q.1.1 (q.1.2, q.2) * C q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hBd : (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      |F q.1.1 (q.1.2, q.2) * C q.1.1|
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤ M) :
    Integrable (fun v ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) * C v) volume ∧
    |∫ v, (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) * C v| ≤ M := by
  have hInt' : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F r.1 r.2 * C r.1)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hInt
  have houter := hInt'.integral_prod_left
  have heq : (fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      F v p * C v ∂(volume.prod (sphereSurfaceMeasure d))) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
    funext fun v ↦ integral_mul_const (C v) (F v)
  refine ⟨heq ▸ houter, ?_⟩
  rw [← heq, ← integral_prod _ hInt']
  have habs := abs_integral_le_integral_abs
    (f := fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F r.1 r.2 * C r.1)
    (μ := volume.prod (volume.prod (sphereSurfaceMeasure d)))
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp'
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ |F q.1.1 (q.1.2, q.2) * C q.1.1|)
  exact habs.trans (le_trans (le_of_eq hassoc) hBd)

lemma exists_vel_gain_asym_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          {C : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
          guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C →
          Integrable (fun v ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              f₁ A B x v * C v) volume ∧
          |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              f₁ A B x v * C v| ≤
            K * max Mθ 0 * max C₁ 0 *
              (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
                Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2)) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨ν₀, hν₀, hnu_int⟩ :=
    guoNuMem.integral_one_add_norm_rpow_mul_sq_le hd hγ₀ hγ₁ hb
  obtain ⟨K₀, _, hK₀_triple⟩ := exists_velGain_triple_const hd hγ₀ hγ₁ hb
  let Iq : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), qM d v
  let Iqg : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ γ * qM d v
  let K : ℝ := gradCutoffConst d b * ν₀⁻¹ * (Real.sqrt Iq + Real.sqrt Iqg)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (gradCutoffConst_pos hd hb).le (inv_nonneg.mpr hν₀.le))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd {f₁} hf₁_m {C₁} hf₁_bd
      {A B C} x hA hB hC ↦ ?_⟩
  let M₀ := max Mθ 0
  let C₀ := max C₁ 0
  have hθ_bd' : ∀ w, |θ w| ≤ M₀ := fun w ↦ (hθ_bd w).trans (le_max_left _ _)
  have hf₁_bd' : ∀ w, |f₁ w| ≤ C₀ * qM d w := fun w ↦
    (hf₁_bd w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (qM_pos w).le)
  obtain ⟨_, _, hAg_int, hAg_le, hA0_int, _⟩ := hnu_int hA
  obtain ⟨_, _, hBg_int, hBg_le, hB0_int, _⟩ := hnu_int hB
  obtain ⟨_, _, hCg_int, hCg_le, hC0_int, hC0_le⟩ := hnu_int hC
  have hng_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ) :=
    continuous_norm.measurable.pow_const γ
  have hng_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ :=
    fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ
  have hqm_m : Measurable (qM d) := (contDiff_qM d).continuous.measurable
  have hqm_nn : ∀ v, 0 ≤ qM d v := fun v ↦ (qM_pos v).le
  have hngqm_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * qM d v) :=
    hng_m.mul hqm_m
  have hngqm_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ * qM d v :=
    fun v ↦ mul_nonneg (hng_nn v) (hqm_nn v)
  have hq0_int : Integrable (qM d) volume :=
    (integrable_poly_mul_qM d 0).congr (.of_forall fun v ↦ by simp)
  have hqg_int : Integrable (fun v ↦ ‖v‖ ^ γ * qM d v) volume :=
    integrable_rpow_norm_mul_qM hγ₀ hγ₁
  have hA0_int' : Integrable (fun v ↦ (1 : ℝ) * (A x v) ^ 2) volume := by simpa using hA0_int
  have hB0_int' : Integrable (fun v ↦ (1 : ℝ) * (B x v) ^ 2) volume := by simpa using hB0_int
  have hC0_int' : Integrable (fun v ↦ (1 : ℝ) * (C v) ^ 2) volume := by simpa using hC0_int
  obtain ⟨hT1_int, hT1_le⟩ := triple_symCutoff_elastic_cs_asym hd hb hng_m measurable_const
    hng_m hqm_m hng_nn (fun _ ↦ zero_le_one) hng_nn hqm_nn hA.1 hB.1 hC.1
    hAg_int hB0_int' hCg_int hq0_int
  obtain ⟨hT2_int, hT2_le⟩ := triple_symCutoff_elastic_cs_asym hd hb measurable_const hng_m
    hng_m hqm_m (fun _ ↦ zero_le_one) hng_nn hng_nn hqm_nn hA.1 hB.1 hC.1
    hA0_int' hBg_int hCg_int hq0_int
  obtain ⟨hT3_int, hT3_le⟩ := triple_symCutoff_elastic_cs_asym hd hb hng_m measurable_const
    measurable_const hngqm_m hng_nn (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hAg_int hB0_int' hC0_int' hqg_int
  obtain ⟨hT4_int, hT4_le⟩ := triple_symCutoff_elastic_cs_asym hd hb measurable_const hng_m
    measurable_const hngqm_m (fun _ ↦ zero_le_one) hng_nn (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hA0_int' hBg_int hC0_int' hqg_int
  have hG_int := (hK₀_triple hθ_m hθ_bd hf₁_m hf₁_bd hA hB hC).1
  have hae_sph : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hG_abs_le := integrable_abs_le_const_mul_add4_asym hG_int (c := M₀ * C₀)
    hT1_int hT2_int hT3_int hT4_int (by
      filter_upwards [hae_sph] with q hq
      have hgam1 : ‖q.1.1 - q.1.2‖ ^ (γ / 2) ≤
          ‖q.1.1‖ ^ (γ / 2) + ‖q.1.2‖ ^ (γ / 2) :=
        norm_sub_rpow_le (by linarith) (by linarith) q.1.1 q.1.2
      have hgam2 : ‖q.1.1 - q.1.2‖ ^ (γ / 2) ≤
          ‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ (γ / 2) +
            ‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ (γ / 2) := by
        rw [← norm_elasticPostVel_sub_eq q.1.1 q.1.2 hq]
        exact norm_sub_rpow_le (by linarith) (by linarith) _ _
      have hgam_prod : ‖q.1.1 - q.1.2‖ ^ γ ≤
          (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
          (Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
            Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ)) := by
        rw [rpow_half_sq_eq_asym]
        have h1' : Real.sqrt (‖q.1.1 - q.1.2‖ ^ γ) ≤
            Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ) := by
          simpa only [← rpow_half_eq_sqrt_asym] using hgam1
        have h2' : Real.sqrt (‖q.1.1 - q.1.2‖ ^ γ) ≤
            Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
              Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ) := by
          simpa only [← rpow_half_eq_sqrt_asym] using hgam2
        exact mul_le_mul h1' h2' (Real.sqrt_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hG_abs : |velGainIntegrand d γ b θ f₁ (A x) (B x) q.1.1 (q.1.2, q.2) * C q.1.1| =
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A x (elasticPostVel q.1.1 q.1.2 q.2)| *
            |B x (elasticPostVelStar q.1.1 q.1.2 q.2)| * |C q.1.1| := by
        rw [velGainIntegrand_def]
        simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ),
          abs_of_nonneg (symCutoffProfile_nonneg b _)]
        ring
      rw [hG_abs]
      have hs := symCutoffProfile_nonneg b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)
      have hM₀ : 0 ≤ M₀ := le_max_right _ _
      have hC₀ : 0 ≤ C₀ := le_max_right _ _
      have hqm_sqrt : qM d q.1.2 ≤ Real.sqrt (qM d q.1.2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [qM_pos q.1.2, qM_le_one q.1.2])
      have hf₁_sqrt : |f₁ q.1.2| ≤ C₀ * Real.sqrt (qM d q.1.2) :=
        (hf₁_bd' _).trans (mul_le_mul_of_nonneg_left hqm_sqrt hC₀)
      have h1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| ≤
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
            (Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
              Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ))) *
            M₀ * (C₀ * Real.sqrt (qM d q.1.2)) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hgam_prod hs) (hθ_bd' _) (abs_nonneg _)
            (mul_nonneg hs (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
          hf₁_sqrt (abs_nonneg _) (mul_nonneg (mul_nonneg hs (by positivity)) hM₀)
      have hstep1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A x (elasticPostVel q.1.1 q.1.2 q.2)| *
            |B x (elasticPostVelStar q.1.1 q.1.2 q.2)| * |C q.1.1| ≤
          M₀ * C₀ * (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
            (Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
              Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ))) *
            Real.sqrt (qM d q.1.2) * |A x (elasticPostVel q.1.1 q.1.2 q.2)| *
            |B x (elasticPostVelStar q.1.1 q.1.2 q.2)| * |C q.1.1|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          h1 (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
      refine hstep1.trans_eq ?_
      simp only [Real.sqrt_one, one_mul, Real.sqrt_mul (hng_nn _)]
      ring)
  have hcomb := vel_asym_cs_combine hd hγ₀ hγ₁ hb hν₀ hAg_le hBg_le hCg_le hC0_le
    hT1_le hT2_le hT3_le hT4_le
  obtain ⟨hInt', hBd'⟩ := triple_abs_to_bilinear_asym hG_int
    (hG_abs_le.trans (mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))))
  have heq : (fun v ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ
      (gainShiftA d) (gainShiftB d) f₁ A B x v * C v) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ f₁ (A x) (B x) v p
        ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
    funext fun v ↦ by rw [guoGammaPhaseShiftOp_gain_eq_velGain x v]
  rw [heq]
  refine ⟨hInt', hBd'.trans_eq ?_⟩
  dsimp only [K, Iq, Iqg, M₀, C₀]; ring

lemma exists_vel_loss_asym_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          {C : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
          guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C →
          Integrable (fun v ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              f₁ A B x v * C v) volume ∧
          |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              f₁ A B x v * C v| ≤
            K * max Mθ 0 * max C₁ 0 *
              (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
                Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2)) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨ν₀, hν₀, hnu_int⟩ :=
    guoNuMem.integral_one_add_norm_rpow_mul_sq_le hd hγ₀ hγ₁ hb
  obtain ⟨K₀, _, hK₀_triple⟩ := exists_velLoss_triple_const hd hγ₀ hγ₁ hb
  let Iq : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), qM d v
  let Iqg : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ γ * qM d v
  let K : ℝ := gradCutoffConst d b * ν₀⁻¹ * (Real.sqrt Iq + Real.sqrt Iqg)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (gradCutoffConst_pos hd hb).le (inv_nonneg.mpr hν₀.le))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd {f₁} hf₁_m {C₁} hf₁_bd
      {A B C} x hA hB hC ↦ ?_⟩
  let M₀ := max Mθ 0
  let C₀ := max C₁ 0
  have hθ_bd' : ∀ w, |θ w| ≤ M₀ := fun w ↦ (hθ_bd w).trans (le_max_left _ _)
  have hf₁_bd' : ∀ w, |f₁ w| ≤ C₀ * qM d w := fun w ↦
    (hf₁_bd w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (qM_pos w).le)
  obtain ⟨_, _, hAg_int, hAg_le, hA0_int, _⟩ := hnu_int hA
  obtain ⟨_, _, hBg_int, hBg_le, hB0_int, _⟩ := hnu_int hB
  obtain ⟨_, _, hCg_int, hCg_le, hC0_int, hC0_le⟩ := hnu_int hC
  have hng_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ) :=
    continuous_norm.measurable.pow_const γ
  have hng_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ :=
    fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ
  have hqm_m : Measurable (qM d) := (contDiff_qM d).continuous.measurable
  have hqm_nn : ∀ v, 0 ≤ qM d v := fun v ↦ (qM_pos v).le
  have hngqm_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * qM d v) :=
    hng_m.mul hqm_m
  have hngqm_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ * qM d v :=
    fun v ↦ mul_nonneg (hng_nn v) (hqm_nn v)
  have hq0_int : Integrable (qM d) volume :=
    (integrable_poly_mul_qM d 0).congr (.of_forall fun v ↦ by simp)
  have hqg_int : Integrable (fun v ↦ ‖v‖ ^ γ * qM d v) volume :=
    integrable_rpow_norm_mul_qM hγ₀ hγ₁
  have hA0_int' : Integrable (fun v ↦ (1 : ℝ) * (A x v) ^ 2) volume := by simpa using hA0_int
  have hB0_int' : Integrable (fun v ↦ (1 : ℝ) * (B x v) ^ 2) volume := by simpa using hB0_int
  have hC0_int' : Integrable (fun v ↦ (1 : ℝ) * (C v) ^ 2) volume := by simpa using hC0_int
  obtain ⟨hT1_int, hT1_le⟩ := triple_symCutoff_direct_cs_asym hd hb hng_m measurable_const
    hng_m hqm_m hng_nn (fun _ ↦ zero_le_one) hng_nn hqm_nn hA.1 hB.1 hC.1
    hAg_int hB0_int' hCg_int hq0_int
  obtain ⟨hT2_int, hT2_le⟩ := triple_symCutoff_direct_cs_asym hd hb measurable_const hng_m
    hng_m hqm_m (fun _ ↦ zero_le_one) hng_nn hng_nn hqm_nn hA.1 hB.1 hC.1
    hA0_int' hBg_int hCg_int hq0_int
  obtain ⟨hT3_int, hT3_le⟩ := triple_symCutoff_direct_cs_asym hd hb hng_m measurable_const
    measurable_const hngqm_m hng_nn (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hAg_int hB0_int' hC0_int' hqg_int
  obtain ⟨hT4_int, hT4_le⟩ := triple_symCutoff_direct_cs_asym hd hb measurable_const hng_m
    measurable_const hngqm_m (fun _ ↦ zero_le_one) hng_nn (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hA0_int' hBg_int hC0_int' hqg_int
  have hG_int := (hK₀_triple hθ_m hθ_bd hf₁_m hf₁_bd hA hB hC).1
  have hG_abs_le := integrable_abs_le_const_mul_add4_asym hG_int (c := M₀ * C₀)
    hT1_int hT2_int hT3_int hT4_int (.of_forall fun q ↦ by
      have hgam1 : ‖q.1.1 - q.1.2‖ ^ (γ / 2) ≤
          ‖q.1.1‖ ^ (γ / 2) + ‖q.1.2‖ ^ (γ / 2) :=
        norm_sub_rpow_le (by linarith) (by linarith) q.1.1 q.1.2
      have hgam_prod : ‖q.1.1 - q.1.2‖ ^ γ ≤
          (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
          (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) := by
        rw [rpow_half_sq_eq_asym]
        have h1' : Real.sqrt (‖q.1.1 - q.1.2‖ ^ γ) ≤
            Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ) := by
          simpa only [← rpow_half_eq_sqrt_asym] using hgam1
        exact mul_le_mul h1' h1' (Real.sqrt_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hG_abs : |velLossIntegrand d γ b θ f₁ (A x) (B x) q.1.1 (q.1.2, q.2) * C q.1.1| =
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A x q.1.1| * |B x q.1.2| * |C q.1.1| := by
        rw [velLossIntegrand_def]
        simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ),
          abs_of_nonneg (symCutoffProfile_nonneg b _)]
        ring
      rw [hG_abs]
      have hs := symCutoffProfile_nonneg b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)
      have hM₀ : 0 ≤ M₀ := le_max_right _ _
      have hC₀ : 0 ≤ C₀ := le_max_right _ _
      have hqm_sqrt : qM d q.1.2 ≤ Real.sqrt (qM d q.1.2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [qM_pos q.1.2, qM_le_one q.1.2])
      have hf₁_sqrt : |f₁ q.1.2| ≤ C₀ * Real.sqrt (qM d q.1.2) :=
        (hf₁_bd' _).trans (mul_le_mul_of_nonneg_left hqm_sqrt hC₀)
      have h1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| ≤
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
              (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ))) *
            M₀ * (C₀ * Real.sqrt (qM d q.1.2)) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hgam_prod hs) (hθ_bd' _) (abs_nonneg _)
            (mul_nonneg hs (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
          hf₁_sqrt (abs_nonneg _) (mul_nonneg (mul_nonneg hs (by positivity)) hM₀)
      have hstep1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A x q.1.1| * |B x q.1.2| * |C q.1.1| ≤
          M₀ * C₀ * (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
              (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ))) *
            Real.sqrt (qM d q.1.2) * |A x q.1.1| * |B x q.1.2| * |C q.1.1|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          h1 (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
      refine hstep1.trans_eq ?_
      simp only [Real.sqrt_one, one_mul, Real.sqrt_mul (hng_nn _)]
      ring)
  have hcomb := vel_asym_cs_combine hd hγ₀ hγ₁ hb hν₀ hAg_le hBg_le hCg_le hC0_le
    hT1_le hT2_le hT3_le hT4_le
  obtain ⟨hInt', hBd'⟩ := triple_abs_to_bilinear_asym hG_int
    (hG_abs_le.trans (mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))))
  have heq : (fun v ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ
      (lossShiftA d) (lossShiftB d) f₁ A B x v * C v) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b θ f₁ (A x) (B x) v p
        ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
    funext fun v ↦ by rw [guoGammaPhaseShiftOp_loss_eq_velLoss x v]
  rw [heq]
  refine ⟨hInt', hBd'.trans_eq ?_⟩
  dsimp only [K, Iq, Iqg, M₀, C₀]; ring

lemma exists_vel_guoGammaWith_asym_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
          guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
          Integrable (fun v ↦ guoGammaWith d γ b θ A B v * C v) volume ∧
          |∫ v, guoGammaWith d γ b θ A B v * C v| ≤
            K * max Mθ 0 *
              (Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) +
                Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2)) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K₁, hK₁_nn, hbd1⟩ := exists_vel_gain_asym_bilinear_const hd hγ₀ hγ₁ hb
  obtain ⟨K₂, hK₂_nn, hbd2⟩ := exists_vel_loss_asym_bilinear_const hd hγ₀ hγ₁ hb
  have hf1_qm := hasQMDecay_sqrt_standardMaxwellian d
  have hf1_m : Measurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d w)) :=
    hf1_qm.1.continuous.measurable
  obtain ⟨C₁, _, hf1_bd0⟩ := hf1_qm.2 0
  have hf1_bd : ∀ w : EuclideanSpace ℝ (Fin d),
      |Real.sqrt (standardMaxwellian d w)| ≤ C₁ * qM d w :=
    fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hf1_bd0 w
  let C₀ := max C₁ 0
  let K := (K₁ + K₂) * C₀
  have hK_nn : 0 ≤ K := mul_nonneg (add_nonneg hK₁_nn hK₂_nn) (le_max_right _ _)
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd {A B C} hA hB hC ↦ ?_⟩
  let A_t : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ A
  let B_t : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ B
  obtain ⟨hIg1, hBg1⟩ := hbd1 hθ_m hθ_bd hf1_m hf1_bd (A := A_t) (B := B_t) 0 hA hB hC
  obtain ⟨hIl1, hBl1⟩ := hbd2 hθ_m hθ_bd hf1_m hf1_bd (A := A_t) (B := B_t) 0 hA hB hC
  obtain ⟨hIg2, hBg2⟩ := hbd1 hθ_m hθ_bd hf1_m hf1_bd (A := B_t) (B := A_t) 0 hB hA hC
  obtain ⟨hIl2, hBl2⟩ := hbd2 hθ_m hθ_bd hf1_m hf1_bd (A := B_t) (B := A_t) 0 hB hA hC
  have hae1 := ae_integrable_velGainIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd hA hB
  have hae2 := ae_integrable_velLossIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd hA hB
  have hae1' := ae_integrable_velGainIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd hB hA
  have hae2' := ae_integrable_velLossIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd hB hA
  have hraw1_eq : (fun v ↦ guoGammaRawWith d γ b θ A B v * C v) =ᵐ[volume] fun v ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A_t B_t 0 v * C v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A_t B_t 0 v * C v := by
    filter_upwards [hae1, hae2] with v hv1 hv2
    have hsub_i : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p -
        velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) =
        (∫ p, velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d))) -
        ∫ p, velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d)) :=
      integral_sub hv1 hv2
    rw [guoGammaPhaseShiftOp_gain_eq_velGain 0 v, guoGammaPhaseShiftOp_loss_eq_velLoss 0 v,
      guoGammaRawWith_def, ← sub_mul]
    congr 1
    dsimp only [A_t, B_t]
    let d1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p -
      velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
    rw [← hsub_i, integral_prod d1 (hv1.sub hv2)]
    congr 1; ext vStar; congr 1; ext uω
    simp only [d1, velGainIntegrand_def, velLossIntegrand_def, gradCutoffKernel_apply]
    ring
  have hraw2_eq : (fun v ↦ guoGammaRawWith d γ b θ B A v * C v) =ᵐ[volume] fun v ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) B_t A_t 0 v * C v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) B_t A_t 0 v * C v := by
    filter_upwards [hae1', hae2'] with v hv1 hv2
    have hsub_i : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) B A v p -
        velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) B A v p
        ∂(volume.prod (sphereSurfaceMeasure d))) =
        (∫ p, velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) B A v p
          ∂(volume.prod (sphereSurfaceMeasure d))) -
        ∫ p, velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) B A v p
          ∂(volume.prod (sphereSurfaceMeasure d)) :=
      integral_sub hv1 hv2
    rw [guoGammaPhaseShiftOp_gain_eq_velGain 0 v, guoGammaPhaseShiftOp_loss_eq_velLoss 0 v,
      guoGammaRawWith_def, ← sub_mul]
    congr 1
    dsimp only [A_t, B_t]
    let d2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) B A v p -
      velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) B A v p
    rw [← hsub_i, integral_prod d2 (hv1.sub hv2)]
    congr 1; ext vStar; congr 1; ext uω
    simp only [d2, velGainIntegrand_def, velLossIntegrand_def, gradCutoffKernel_apply]
    ring
  have hraw1_int : Integrable (fun v ↦ guoGammaRawWith d γ b θ A B v * C v) volume :=
    (hIg1.sub hIl1).congr hraw1_eq.symm
  have hraw2_int : Integrable (fun v ↦ guoGammaRawWith d γ b θ B A v * C v) volume :=
    (hIg2.sub hIl2).congr hraw2_eq.symm
  have heq : (fun v ↦ guoGammaWith d γ b θ A B v * C v) =
      fun v ↦ (1 / 2 : ℝ) * (guoGammaRawWith d γ b θ A B v * C v +
        guoGammaRawWith d γ b θ B A v * C v) := by
    ext v; rw [guoGammaWith_def]; ring
  refine ⟨heq ▸ (hraw1_int.add hraw2_int).const_mul _, ?_⟩
  rw [heq, integral_const_mul, integral_add hraw1_int hraw2_int, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hraw1_bd : |∫ v, guoGammaRawWith d γ b θ A B v * C v| ≤
      K * max Mθ 0 *
        (Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) +
          Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2)) *
        Real.sqrt (guoNuNormSq d γ b C) := by
    rw [integral_congr_ae hraw1_eq, integral_sub hIg1 hIl1]
    calc |(_ : ℝ) - _| ≤ |∫ v, _ * C v| + |∫ v, _ * C v| := abs_sub _ _
      _ ≤ _ := (add_le_add hBg1 hBl1).trans_eq (by dsimp only [K, C₀, A_t, B_t]; ring)
  have hraw2_bd : |∫ v, guoGammaRawWith d γ b θ B A v * C v| ≤
      K * max Mθ 0 *
        (Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) +
          Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2)) *
        Real.sqrt (guoNuNormSq d γ b C) := by
    rw [integral_congr_ae hraw2_eq, integral_sub hIg2 hIl2]
    calc |(_ : ℝ) - _| ≤ |∫ v, _ * C v| + |∫ v, _ * C v| := abs_sub _ _
      _ ≤ _ := (add_le_add hBg2 hBl2).trans_eq (by dsimp only [K, C₀, A_t, B_t]; ring)
  calc (1 / 2 : ℝ) * |(∫ v, guoGammaRawWith d γ b θ A B v * C v) +
        ∫ v, guoGammaRawWith d γ b θ B A v * C v|
      ≤ (1 / 2 : ℝ) * (|∫ v, guoGammaRawWith d γ b θ A B v * C v| +
          |∫ v, guoGammaRawWith d γ b θ B A v * C v|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ _ := by linarith

lemma exists_vel_guoGamma_asym_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
        Integrable (fun v ↦ guoGamma d γ b A B v * C v) volume ∧
        |∫ v, guoGamma d γ b A B v * C v| ≤
          K * (Real.sqrt (∫ v, (A v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B) +
            Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (∫ v, (B v) ^ 2)) *
            Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_vel_guoGammaWith_asym_bilinear_const hd hγ₀ hγ₁ hb
  refine ⟨K, hK_nn, fun {A B C} hA hB hC ↦ ?_⟩
  obtain ⟨hInt, hBd⟩ := hbd (θ := fun _ ↦ (1 : ℝ)) measurable_const (Mθ := 1)
    (fun _ ↦ by norm_num) hA hB hC
  have heq : (fun v ↦ guoGamma d γ b A B v * C v) =
      fun v ↦ guoGammaWith d γ b (fun _ ↦ 1) A B v * C v := by
    ext v; rw [guoGammaWith_one]
  rw [heq]
  refine ⟨hInt, ?_⟩
  simpa [max_eq_left zero_le_one] using hBd

end AsymmetricVelBounds

end MeasureTheory
