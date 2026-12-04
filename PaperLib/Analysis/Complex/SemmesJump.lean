/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SemmesStokes

/-!
# Semmes Jump Identification and Cauchy Decomposition on `ρ(ℝ)`

This module completes the jump identification step in Semmes's Beltrami–Cauchy representation
theorem (`Complex.hasBoundedCauchyDecomposition_of_pullback`). Given a compactly supported
`k`-Beltrami homeomorphism `ρ : ℂ ≃ₜ ℂ` satisfying Gehring reverse Hölder, uniform singular TWB
integrability, weak quasisymmetry, bi-Lipschitz regularity along `ℝ`, and complex differentiability
with nonvanishing derivative on `ℝ`, together with a compact `E ⊆ ρ(ℝ)` whose preimage
`ρ ⁻¹' E` is a compact real Denjoy set and a bounded holomorphic function `F ∈ H^∞(Eᶜ)` whose
Cauchy–Pompeiu pullback `g_tilde = F ∘ ρ - P(μ ∂_z(F ∘ ρ))` lies in `H^∞((ρ ⁻¹' E)ᶜ)`:

1. Obtain the Denjoy jump density `ψ` of `g_tilde` on `ρ ⁻¹' E` via
   `exists_hasBoundedCauchyDecomposition_of_isRealDenjoyCompact`.
2. Push `ψ` forward along `ρ` with the unit-tangent rotation factor via
   `memLp_pushforward_unitTangent`, obtaining `φ_F ∈ L^∞(curveArcLengthMeasure E)` such that
   `ψ(t) * ρ'(t) = φ_F(ρ(t)) * ‖ρ'(t)‖` on `{t : ℝ | ρ(t) ∈ E}`.
3. For every `z₀ ∈ ℂ` with `z₀.im ≠ 0`, compare `tendsto_avg_pullback_jump` (limit
   `F₁(ρ z₀) * 2πi`) against the 6-term telescoping expansion across `[-A, A]`, whose error terms
   vanish in vertical-averaged `L¹` norm by `tendsto_avg_fderiv_real_trace`, uniform continuity
   of `(ρ z - ρ z₀)⁻¹`, `tendsto_avg_jump_planarCauchyPompeiu`, and `tendsto_avg_poisson_jump`.
   Identify the limit via `offCurveCauchyIntegral_eq_integral_ofReal` to obtain
   `F(ρ z₀) = limitAtInfty F + offCurveCauchyIntegral E φ_F (ρ z₀)`.
4. Extend from `{ρ z₀ | z₀.im ≠ 0}` to all of `Eᶜ` by density and continuity of both sides.

## Main declarations

- `Complex.hasBoundedCauchyDecomposition_of_pullback`: exact Cauchy jump representation of both
  `F` across `E` and `g_tilde` across `ρ ⁻¹' E` with rotated pullback jump density.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace Complex

open PaperLib.Complex

section SemmesJumpHelpers

/-- Real-valued slice integrability helper on `semmesHorizStrip A σ η`, derived from the
complex-valued `semmesHorizStrip_slice_integrable` via `Complex.ofRealCLM` and `Complex.reCLM`. -/
private lemma semmesHorizStrip_slice_integrable_real {A σ η : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {g : ℂ → ℝ} (hg : IntegrableOn g (semmesHorizStrip A σ η) volume) :
    IntegrableOn (fun ε : ℝ ↦ ∫ x in Icc (-A) A, g ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I))
      (Icc η (2 * η)) volume ∧
    ∀ᵐ ε : ℝ ∂(volume.restrict (Icc η (2 * η))),
      IntegrableOn (fun x : ℝ ↦ g ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I)) (Icc (-A) A) volume := by
  have hcg : IntegrableOn (fun z : ℂ ↦ (g z : ℂ)) (semmesHorizStrip A σ η) volume :=
    Complex.ofRealCLM.integrable_comp hg
  obtain ⟨hout, hae⟩ := semmesHorizStrip_slice_integrable hσ hcg
  refine ⟨?_, ?_⟩
  · have hre := Complex.reCLM.integrable_comp hout
    exact hre.congr (ae_of_all _ fun ε ↦ by
      change (∫ x in Icc (-A) A, ((g ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I) : ℝ) : ℂ)).re = _
      rw [integral_complex_ofReal, Complex.ofReal_re])
  · filter_upwards [hae] with ε hε
    exact (Complex.reCLM.integrable_comp hε).congr (ae_of_all _ fun x ↦ by simp)

private lemma isCompact_semmesHorizStrip (A σ η : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsCompact (semmesHorizStrip A σ η) := by
  rcases hσ with rfl | rfl
  · rw [semmesHorizStrip_eq_preimage_pos]
    exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  · rw [semmesHorizStrip_eq_preimage_neg]
    exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

/-- Six-term telescoping algebraic identity for the pullback Cauchy jump integrand. -/
private lemma pullback_jump_telescope (f1p f1m dp dm d0 kp km k0 fp pm gp gm fx : ℂ)
    (hrel : f1p - f1m = (gp - gm) + (fp - pm)) :
    (f1p * dp * kp - f1m * dm * km) - fx * d0 * k0 =
      f1p * (dp - d0) * kp - f1m * (dm - d0) * km +
      f1p * d0 * (kp - k0) - f1m * d0 * (km - k0) +
      (fp - pm) * d0 * k0 + ((gp - gm) - fx) * d0 * k0 := by
  linear_combination (d0 * k0) * hrel

end SemmesJumpHelpers

section SemmesJumpIdentification

/-- **Semmes jump identification**: given a compactly supported `k`-Beltrami solution `ρ` with
Gehring reverse Hölder, uniform singular TWB integrability, weak quasisymmetry, bi-Lipschitz and
nonvanishing `ℂ`-differentiability along `ℝ`, a compact `E ⊆ ρ(ℝ)` with `IsRealDenjoyCompact
(ρ ⁻¹' E)`, and `F ∈ H^∞(Eᶜ)` with Cauchy–Pompeiu pullback `g_tilde = F ∘ ρ - P(μ ∂_z(F ∘ ρ))`,
there exists a bounded jump density `φ_F ∈ L^∞(curveArcLengthMeasure E)` realizing bounded Cauchy
decompositions of both `F` across `E` and `g_tilde` across `ρ ⁻¹' E` (with unit-tangent-rotated
pullback density). -/
theorem hasBoundedCauchyDecomposition_of_pullback {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ) ∧ deriv (ρ : ℂ → ℂ) (t : ℂ) ≠ 0)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    (hdenjoy : IsRealDenjoyCompact (ρ ⁻¹' E))
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F)
    (hh_int : Integrable (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) volume)
    {g_tilde : ℂ → ℂ}
    (hg_eq : ∀ z : ℂ, g_tilde z = (F ∘ ρ) z -
      planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z)
    (hg_hol : IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde)
    (hg_inf : limitAtInfty g_tilde = limitAtInfty F)
    (hh_ker : ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
      Integrable (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀)) volume) :
    ∃ φ_F : ℂ → ℂ,
      HasBoundedCauchyDecomposition E F φ_F (limitAtInfty F) ∧
      HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde
        (fun z : ℂ ↦ φ_F (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z))
        (limitAtInfty F) := by
  let h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z
  let F₁ : ℂ → ℂ := fun w ↦ F w - limitAtInfty F
  obtain ⟨ψ, hdec_g0, _⟩ :=
    exists_hasBoundedCauchyDecomposition_of_isRealDenjoyCompact hdenjoy hg_hol
  have hdec_g : HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde ψ (limitAtInfty F) :=
    hg_inf ▸ hdec_g0
  let φ_F : ℂ → ℂ := fun w ↦
    ψ (ρ.symm w) *
      (deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ) /
        (‖deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ)‖ : ℂ))
  obtain ⟨hφ_memLp, hφ_rot, hdec_g_rot⟩ :=
    memLp_pushforward_unitTangent hL hbilip hdiff hE_comp hE_sub hdec_g
  refine ⟨φ_F, ⟨hφ_memLp, ?_⟩, hdec_g_rot⟩
  -- Basic geometric setup: preimage of `E`, bounding radius `A`, real subset `S₀`.
  have hpre_comp : IsCompact (ρ ⁻¹' E) := ρ.isCompact_preimage.mpr hE_comp
  have hpre_real : ρ ⁻¹' E ⊆ Complex.ofReal '' Set.univ := fun z hz ↦ by
    rcases hE_sub hz with ⟨w, hw, hwz⟩
    exact ρ.injective hwz ▸ hw
  have him_sub : {z : ℂ | z.im ≠ 0} ⊆ (ρ ⁻¹' E)ᶜ := fun z hz hm ↦ by
    obtain ⟨t, _, ht⟩ := hpre_real hm
    have := congrArg Complex.im ht
    simp at this
    exact hz this.symm
  obtain ⟨R₁, hR₁⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R₂, hR₂⟩ := hpre_comp.isBounded.subset_closedBall (0 : ℂ)
  set A : ℝ := max (max R₁ R₂) 0 + 1
  have hA : 0 < A := by positivity
  have hA_μ : ∀ z ∈ tsupport μ, ‖z‖ < A := fun z hz ↦ by
    have h1 : ‖z‖ ≤ R₁ := by simpa [mem_closedBall_zero_iff] using hR₁ hz
    linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
  have hA_E : ∀ z ∈ ρ ⁻¹' E, ‖z‖ < A := fun z hz ↦ by
    have h1 : ‖z‖ ≤ R₂ := by simpa [mem_closedBall_zero_iff] using hR₂ hz
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
  let S₀ : Set ℝ := {t : ℝ | (t : ℂ) ∈ ρ ⁻¹' E}
  have hS₀_meas : MeasurableSet S₀ :=
    (hpre_comp.isClosed.preimage Complex.continuous_ofReal).measurableSet
  have hS₀_sub : S₀ ⊆ Icc (-A) A := fun t ht ↦ by
    have h1 : |t| < A := by simpa [Complex.norm_real] using hA_E (t : ℂ) ht
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hS₀_img : Complex.ofReal '' S₀ = ρ ⁻¹' E := by
    ext z; simp only [mem_image, S₀, mem_ofPred_eq]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ht,
      fun hz ↦ by obtain ⟨t, _, rfl⟩ := hpre_real hz; exact ⟨t, hz, rfl⟩⟩
  have hcompS : IsCompact S₀ :=
    Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hpre_comp
  have hμ0 : curveArcLengthMeasure (ρ ⁻¹' E) = Measure.map Complex.ofReal (volume.restrict S₀) := by
    rw [← hS₀_img, curveArcLengthMeasure_ofReal_image hS₀_meas]
  have hfinS : IsFiniteMeasure (volume.restrict S₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompS.measure_lt_top⟩
  have hfin0 : IsFiniteMeasure (curveArcLengthMeasure (ρ ⁻¹' E)) := by
    rw [hμ0]; exact Measure.isFiniteMeasure_map _ _
  let f : ℝ → ℂ := S₀.indicator (fun s : ℝ ↦ ψ (s : ℂ))
  have hf_int : Integrable f volume := by
    have h1 := hdec_g.memLp.integrable le_top
    rw [hμ0] at h1
    have h2 : Integrable (fun s : ℝ ↦ ψ (s : ℂ)) (volume.restrict S₀) :=
      (integrable_map_measure h1.aestronglyMeasurable
        Complex.continuous_ofReal.measurable.aemeasurable).mp h1
    exact IntegrableOn.integrable_indicator h2 hS₀_meas
  -- Bounds and measurability for `F₁` and `deriv ρ` on `ℝ`.
  have hF₁_diff : DifferentiableOn ℂ F₁ Eᶜ :=
    hF.differentiableOn.sub (differentiableOn_const _)
  have hF₁_zero : Tendsto F₁ (cocompact ℂ) (𝓝 0) := by
    simpa [F₁, sub_self] using
      (tendsto_cocompact_limitAtInfty hE_comp hF).sub
        (tendsto_const_nhds (x := limitAtInfty F))
  set M_F : ℝ := 2 * BoundedHolomorphicAlg.supNorm Eᶜ F + 1
  have hMF_pos : 0 < M_F := by
    have := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ F
    linarith
  have hF₁_bd : ∀ w ∈ Eᶜ, ‖F₁ w‖ ≤ M_F := fun w hw ↦ by
    have h1 := BoundedHolomorphicAlg.norm_apply_le_supNorm hF hw
    have h2 := norm_limitAtInfty_le_supNorm hE_comp hF
    calc ‖F w - limitAtInfty F‖ ≤ ‖F w‖ + ‖limitAtInfty F‖ := norm_sub_le _ _
      _ ≤ M_F := by linarith
  have hd0_le : ∀ t : ℝ, ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ ≤ L := fun t ↦
    (deriv_ofReal_bounds hbilip (fun s ↦ (hdiff s).1) t).2
  have hd0_meas : Measurable (fun t : ℝ ↦ deriv (ρ : ℂ → ℂ) (t : ℂ)) :=
    measurable_deriv_ofReal (fun s ↦ (hdiff s).1)
  have hL_pos : 0 < L := by linarith
  -- Continuity of `planarCauchyPompeiu h` on `{z | z.im ≠ 0}` from `g_tilde = F ∘ ρ - P h`.
  have hP_cont : ContinuousOn (planarCauchyPompeiu h) {z : ℂ | z.im ≠ 0} := by
    have hFρ_c : ContinuousOn (F ∘ ρ) (ρ ⁻¹' E)ᶜ :=
      hF.differentiableOn.continuousOn.comp ρ.continuous.continuousOn fun _ hz ↦ hz
    have hdiff_c : ContinuousOn (fun z : ℂ ↦ (F ∘ ρ) z - g_tilde z) (ρ ⁻¹' E)ᶜ :=
      hFρ_c.sub hg_hol.differentiableOn.continuousOn
    refine (hdiff_c.mono him_sub).congr fun z _ ↦ ?_
    dsimp only
    rw [hg_eq z, sub_sub_cancel]
  -- Four `L¹`-averaged limit theorems (independent of `z₀`).
  have hlim_dpos := tendsto_avg_fderiv_real_trace hρ hTWB hG (by linarith) (by linarith) hqs
    (fun s t ↦ (hbilip s t).2) (fun s ↦ (hdiff s).1) hA (Or.inl rfl)
  have hlim_dneg := tendsto_avg_fderiv_real_trace hρ hTWB hG (by linarith) (by linarith) hqs
    (fun s t ↦ (hbilip s t).2) (fun s ↦ (hdiff s).1) hA (Or.inr rfl)
  have hlim_pomp := tendsto_avg_jump_planarCauchyPompeiu hh_int hP_cont
    (fun z₀ hz₀ ↦ hh_ker z₀ (him_sub hz₀)) A
  have hlim_pois := tendsto_avg_poisson_jump hpre_comp hpre_real hdec_g A
  have hDρ_loc : IntegrableOn (fderiv ℝ (ρ : ℂ → ℂ)) (closedBall (0 : ℂ) (A + 3)) volume :=
    (hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn
      hρ.isQuasiconformalHomeomorphOn).locallyIntegrableOn_deriv.integrableOn_compact_subset
      (subset_univ _) (isCompact_closedBall (0 : ℂ) (A + 3))
  -- Core step: establish `F (ρ z₀) = limitAtInfty F + offCurveCauchyIntegral E φ_F (ρ z₀)`
  -- for every `z₀ : ℂ` with `z₀.im ≠ 0`.
  have hEq_off_real : ∀ z₀ : ℂ, z₀.im ≠ 0 →
      F (ρ z₀) = limitAtInfty F + offCurveCauchyIntegral E φ_F (ρ z₀) := fun z₀ hz₀_im ↦ by
    set w₀ : ℂ := ρ z₀
    have hw₀ : w₀ ∈ Eᶜ := him_sub hz₀_im
    let J : ℂ := ∫ x in Icc (-A) A,
      f x * deriv (ρ : ℂ → ℂ) (x : ℂ) / (ρ (x : ℂ) - w₀) ∂volume
    have hJ_eq : J = (2 * Real.pi * I) * offCurveCauchyIntegral E φ_F w₀ := by
      have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hind : (fun x : ℝ ↦ f x * deriv (ρ : ℂ → ℂ) (x : ℂ) / (ρ (x : ℂ) - w₀)) =
          S₀.indicator (fun x : ℝ ↦
            φ_F (ρ (x : ℂ)) * ((‖deriv (ρ : ℂ → ℂ) (x : ℂ)‖ : ℝ) : ℂ) / (ρ (x : ℂ) - w₀)) := by
        ext x
        by_cases hx : x ∈ S₀
        · simp only [f, indicator_of_mem hx]
          have hrot := hφ_rot (x : ℂ) hx
          have hne : deriv (ρ : ℂ → ℂ) (x : ℂ) ≠ 0 := (hdiff x).2
          have hmul : ψ (x : ℂ) * deriv (ρ : ℂ → ℂ) (x : ℂ) =
              φ_F (ρ (x : ℂ)) * ((‖deriv (ρ : ℂ → ℂ) (x : ℂ)‖ : ℝ) : ℂ) := by
            rw [← hrot, mul_assoc, div_mul_cancel₀ _ hne]
          rw [hmul]
        · simp only [f, indicator_of_notMem hx, zero_mul, zero_div]
      have hJ_S : J = ∫ x in S₀,
          φ_F (ρ (x : ℂ)) * ((‖deriv (ρ : ℂ → ℂ) (x : ℂ)‖ : ℝ) : ℂ) /
            (ρ (x : ℂ) - w₀) ∂volume := by
        dsimp only [J]
        rw [hind, setIntegral_indicator hS₀_meas, inter_eq_right.mpr hS₀_sub]
      rw [hJ_S, offCurveCauchyIntegral_eq_integral_ofReal hL hbilip (fun s ↦ (hdiff s).1)
        hE_comp hE_sub hφ_memLp, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
      rfl
    have htend_stokes := tendsto_avg_pullback_jump hρ hG hE_comp hE_sub hF₁_diff hF₁_zero
      hA hA_μ hA_E hz₀_im
    -- Show the same vertical-averaged pullback integral tends to `J` as `η → 0⁺`.
    set η₀ : ℝ := min (|z₀.im| / 4) 1
    have hη₀_pos : 0 < η₀ := lt_min (by positivity) zero_lt_one
    set K_box : Set ℂ := equivRealProdCLM ⁻¹' (Icc (-A) A ×ˢ Icc (-(2 * η₀)) (2 * η₀))
    have hK_comp : IsCompact K_box :=
      equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
    have hK_ne : ∀ z ∈ K_box, ρ z - w₀ ≠ 0 := fun z hz h0 ↦ by
      have hzeq : z = z₀ := ρ.injective (sub_eq_zero.mp h0)
      have him : |z.im| ≤ 2 * η₀ := abs_le.mpr hz.2
      have h2 : 2 * η₀ ≤ |z₀.im| / 2 := by linarith [min_le_left (|z₀.im| / 4) 1]
      rw [hzeq] at him
      linarith [abs_pos.mpr hz₀_im]
    let Kfn : ℂ → ℂ := fun z ↦ (ρ z - w₀)⁻¹
    have hK_cont : ContinuousOn Kfn K_box :=
      (ρ.continuous.continuousOn.sub continuousOn_const).inv₀ hK_ne
    have hK_unif : UniformContinuousOn Kfn K_box :=
      hK_comp.uniformContinuousOn_of_continuous hK_cont
    obtain ⟨CK0, hCK0⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
    set C_K : ℝ := max CK0 0 + 1
    have hCK_pos : 0 < C_K := by positivity
    have hK_bd : ∀ z ∈ K_box, ‖Kfn z‖ ≤ C_K := fun z hz ↦
      (hCK0 z hz).trans (by linarith [le_max_left CK0 0])
    have hglim_int : IntegrableOn
        (fun x : ℝ ↦ f x * deriv (ρ : ℂ → ℂ) (x : ℂ) / (ρ (x : ℂ) - w₀))
        (Icc (-A) A) volume := by
      have hK_real : ContinuousOn (fun x : ℝ ↦ Kfn (x : ℂ)) (Icc (-A) A) :=
        hK_cont.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
          ⟨by simpa using hx, by simp [hη₀_pos.le]⟩
      have hasm : AEStronglyMeasurable
          (fun x : ℝ ↦ f x * deriv (ρ : ℂ → ℂ) (x : ℂ) / (ρ (x : ℂ) - w₀))
          (volume.restrict (Icc (-A) A)) := by
        have h1 := (hf_int.integrableOn (s := Icc (-A) A)).aestronglyMeasurable.mul
          hd0_meas.aestronglyMeasurable
        exact (h1.mul (hK_real.aestronglyMeasurable measurableSet_Icc)).congr
          (Eventually.of_forall fun _ ↦ by simp [Kfn, div_eq_mul_inv])
      refine ((hf_int.integrableOn (s := Icc (-A) A)).norm.const_mul (L * C_K)).mono' hasm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hxm : (x : ℂ) ∈ K_box := ⟨by simpa using hx, by simp [hη₀_pos.le]⟩
      rw [div_eq_mul_inv, norm_mul, norm_mul]
      calc ‖f x‖ * ‖deriv (ρ : ℂ → ℂ) (x : ℂ)‖ * ‖(ρ (x : ℂ) - w₀)⁻¹‖
          ≤ ‖f x‖ * L * C_K := by
            gcongr
            · exact hd0_le x
            · exact hK_bd (x : ℂ) hxm
        _ = L * C_K * ‖f x‖ := by ring
    have htend_J : Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
          ∫ x in Icc (-A) A,
            (F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) + (ε : ℂ) * I) - w₀) -
             F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) - (ε : ℂ) * I) - w₀)))
        (𝓝[>] 0) (𝓝 J) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set δ_K : ℝ := δ / (20 * (A * M_F * L) + 1)
      have hδK_pos : 0 < δ_K := by positivity
      obtain ⟨r_K, hrK_pos, hrK⟩ := Metric.uniformContinuousOn_iff.mp hK_unif δ_K hδK_pos
      have h_ev_dpos := Metric.tendsto_nhds.mp hlim_dpos (δ / (5 * M_F * C_K)) (by positivity)
      have h_ev_dneg := Metric.tendsto_nhds.mp hlim_dneg (δ / (5 * M_F * C_K)) (by positivity)
      have h_ev_pomp := Metric.tendsto_nhds.mp hlim_pomp (δ / (5 * L * C_K)) (by positivity)
      have h_ev_pois := Metric.tendsto_nhds.mp hlim_pois (δ / (5 * L * C_K)) (by positivity)
      have hrK3_pos : 0 < r_K / 3 := by positivity
      filter_upwards [Ioo_mem_nhdsGT (lt_min hη₀_pos hrK3_pos),
        h_ev_dpos, h_ev_dneg, h_ev_pomp, h_ev_pois]
        with η ⟨hη_pos, hη_lt⟩ hdpos hdneg hpomp hpois
      have hη_le : η < η₀ := hη_lt.trans_le (min_le_left _ _)
      have h2η_rK : 2 * η < r_K := by linarith [hη_lt.trans_le (min_le_right _ _)]
      have h2η_le : 2 * η ≤ 2 * η₀ := by linarith
      have hη_le1 : 2 * η ≤ 2 := by linarith [min_le_right (|z₀.im| / 4) 1]
      have hstrip_sub_K : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
          semmesHorizStrip A σ η ⊆ K_box := fun {σ} hσ z hz ↦ by
        rw [mem_semmesHorizStrip_iff] at hz
        change z.re ∈ Icc (-A) A ∧ z.im ∈ Icc (-(2 * η₀)) (2 * η₀)
        refine ⟨hz.1, ?_⟩
        rcases hσ with rfl | rfl <;> constructor <;> linarith [hz.2.1, hz.2.2]
      have hstrip_sub_ball : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
          semmesHorizStrip A σ η ⊆ closedBall (0 : ℂ) (A + 3) := fun {σ} hσ z hz ↦ by
        rw [mem_closedBall_zero_iff]
        have hK := hstrip_sub_K hσ hz
        have hre : |z.re| ≤ A := abs_le.mpr hK.1
        have him : |z.im| ≤ 2 * η₀ := abs_le.mpr hK.2
        have hη1 : η₀ ≤ 1 := min_le_right _ _
        linarith [Complex.norm_le_abs_re_add_abs_im z]
      have hstrip_g : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
          IntegrableOn (fun z : ℂ ↦
            F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - w₀))
            (semmesHorizStrip A σ η) volume := fun {σ} hσ ↦ by
        have hmE : MapsTo (ρ : ℂ → ℂ) (semmesHorizStrip A σ η) Eᶜ := fun z hz hm ↦ by
          rw [mem_semmesHorizStrip_iff] at hz
          obtain ⟨t, _, ht⟩ := hpre_real hm
          have := congrArg Complex.im ht; simp at this
          rcases hσ with rfl | rfl <;> linarith [hz.2.1]
        have hgc : ContinuousOn (fun z : ℂ ↦ F₁ (ρ z) / (ρ z - w₀))
            (semmesHorizStrip A σ η) :=
          (hF₁_diff.continuousOn.comp ρ.continuous.continuousOn hmE).div
            (ρ.continuous.continuousOn.sub continuousOn_const)
            fun z hz ↦ hK_ne z (hstrip_sub_K hσ hz)
        obtain ⟨Mg, hMg⟩ :=
          (isCompact_semmesHorizStrip A σ η hσ).exists_bound_of_continuousOn hgc
        have hD1 : IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1)
            (semmesHorizStrip A σ η) volume :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp
            (hDρ_loc.mono_set (hstrip_sub_ball hσ))
        refine ((hD1.norm.const_mul (max Mg 0)).mono'
          ((hgc.aestronglyMeasurable (measurableSet_semmesHorizStrip A σ η)).mul
            hD1.aestronglyMeasurable) ?_).congr (ae_of_all _ fun z ↦ by
              change (F₁ (ρ z) / (ρ z - w₀)) * fderiv ℝ (ρ : ℂ → ℂ) z 1 = _
              ring)
        filter_upwards [ae_restrict_mem (measurableSet_semmesHorizStrip A σ η)] with z hz
        change ‖(F₁ (ρ z) / (ρ z - w₀)) * fderiv ℝ (ρ : ℂ → ℂ) z 1‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hMg z hz).trans (le_max_left Mg 0)) (norm_nonneg _)
      obtain ⟨hg_top_out, hg_top_ae⟩ :=
        semmesHorizStrip_slice_integrable (Or.inl rfl) (hstrip_g (Or.inl rfl))
      obtain ⟨hg_bot_out, hg_bot_ae⟩ :=
        semmesHorizStrip_slice_integrable (Or.inr rfl) (hstrip_g (Or.inr rfl))
      have hstrip_d : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
          IntegrableOn (fun z : ℂ ↦
            ‖fderiv ℝ (ρ : ℂ → ℂ) z 1 - deriv (ρ : ℂ → ℂ) (z.re : ℂ)‖)
            (semmesHorizStrip A σ η) volume := fun {σ} hσ ↦ by
        have hD1 : IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1)
            (semmesHorizStrip A σ η) volume :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp
            (hDρ_loc.mono_set (hstrip_sub_ball hσ))
        have hd_ext : IntegrableOn (fun z : ℂ ↦ deriv (ρ : ℂ → ℂ) (z.re : ℂ))
            (semmesHorizStrip A σ η) volume := by
          refine (integrableOn_const (C := L)
            (isCompact_semmesHorizStrip A σ η hσ).measure_lt_top.ne).mono'
            (hd0_meas.comp Complex.continuous_re.measurable).aestronglyMeasurable ?_
          exact Eventually.of_forall fun z ↦ hd0_le z.re
        exact (hD1.sub hd_ext).norm
      obtain ⟨he1_out, he1_ae⟩ :=
        semmesHorizStrip_slice_integrable_real (Or.inl rfl) (hstrip_d (Or.inl rfl))
      obtain ⟨he2_out, he2_ae⟩ :=
        semmesHorizStrip_slice_integrable_real (Or.inr rfl) (hstrip_d (Or.inr rfl))
      -- Product integrability for `e₅` (Cauchy–Pompeiu jump) and `e₆` (Poisson jump).
      have h5_prod : Integrable (fun p : ℝ × ℝ ↦
            ‖planarCauchyPompeiu h ((p.2 : ℂ) + (p.1 : ℂ) * I) -
              planarCauchyPompeiu h ((p.2 : ℂ) - (p.1 : ℂ) * I)‖)
          ((volume.restrict (Icc η (2 * η))).prod (volume.restrict (Icc (-A) A))) := by
        rw [Measure.prod_restrict]
        have hm1 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
            (Icc η (2 * η) ×ˢ Icc (-A) A) {z : ℂ | z.im ≠ 0} := fun p hp ↦ by
          simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, zero_add,
            Complex.mul_I_im, Complex.ofReal_re]
          linarith [hp.1.1]
        have hm2 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) - (p.1 : ℂ) * I)
            (Icc η (2 * η) ×ˢ Icc (-A) A) {z : ℂ | z.im ≠ 0} := fun p hp ↦ by
          simp only [mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, zero_sub,
            Complex.mul_I_im, Complex.ofReal_re]
          linarith [hp.1.1]
        have hc := ((hP_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            continuous_const)).continuousOn hm1).sub
          (hP_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).sub
            ((Complex.continuous_ofReal.comp continuous_fst).mul
              continuous_const)).continuousOn hm2)).norm
        exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have he5_out : IntegrableOn (fun ε : ℝ ↦ ∫ x in Icc (-A) A,
            ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
              planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖)
          (Icc η (2 * η)) volume := h5_prod.integral_prod_left
      have he5_ae := h5_prod.prod_right_ae
      have h6_prod : Integrable (fun p : ℝ × ℝ ↦
            ‖(g_tilde ((p.2 : ℂ) + (p.1 : ℂ) * I) - g_tilde ((p.2 : ℂ) - (p.1 : ℂ) * I)) -
              f p.2‖)
          ((volume.restrict (Icc η (2 * η))).prod (volume.restrict (Icc (-A) A))) := by
        have hm1 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
            (Icc η (2 * η) ×ˢ Icc (-A) A) (ρ ⁻¹' E)ᶜ := fun p hp ↦ him_sub (by
          simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, zero_add,
            Complex.mul_I_im, Complex.ofReal_re]; linarith [hp.1.1])
        have hm2 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) - (p.1 : ℂ) * I)
            (Icc η (2 * η) ×ˢ Icc (-A) A) (ρ ⁻¹' E)ᶜ := fun p hp ↦ him_sub (by
          simp only [mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, zero_sub,
            Complex.mul_I_im, Complex.ofReal_re]; linarith [hp.1.1])
        have hgt1 : Integrable (fun p : ℝ × ℝ ↦
              g_tilde ((p.2 : ℂ) + (p.1 : ℂ) * I) - g_tilde ((p.2 : ℂ) - (p.1 : ℂ) * I))
            ((volume.restrict (Icc η (2 * η))).prod (volume.restrict (Icc (-A) A))) := by
          rw [Measure.prod_restrict]
          exact ((hg_hol.differentiableOn.continuousOn.comp
            ((Complex.continuous_ofReal.comp continuous_snd).add
              ((Complex.continuous_ofReal.comp continuous_fst).mul
                continuous_const)).continuousOn hm1).sub
            (hg_hol.differentiableOn.continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_snd).sub
                ((Complex.continuous_ofReal.comp continuous_fst).mul
                  continuous_const)).continuousOn hm2)).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        have hgt2 : Integrable (fun p : ℝ × ℝ ↦ f p.2)
            ((volume.restrict (Icc η (2 * η))).prod (volume.restrict (Icc (-A) A))) := by
          have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc η (2 * η))) :=
            integrableOn_const measure_Icc_lt_top.ne
          simpa using h1.smul_prod (hf_int.integrableOn (s := Icc (-A) A))
        exact (hgt1.sub hgt2).norm
      have he6_out : IntegrableOn (fun ε : ℝ ↦ ∫ x in Icc (-A) A,
            ‖(g_tilde ((x : ℂ) + (ε : ℂ) * I) - g_tilde ((x : ℂ) - (ε : ℂ) * I)) - f x‖)
          (Icc η (2 * η)) volume := h6_prod.integral_prod_left
      have he6_ae := h6_prod.prod_right_ae
      -- Rewrite the outer difference `(η : ℂ)⁻¹ * ∫ ε, (∫ x, (top - bot)) - J`.
      have hJ_avg : J = (η : ℂ)⁻¹ * ∫ _ in Icc η (2 * η), J ∂volume := by
        rw [setIntegral_const, Complex.real_smul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), show (2 * η - η : ℝ) = η by ring,
          ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hη_pos.ne'), one_mul]
      let g_diff : ℝ → ℂ := fun ε ↦
        (∫ x in Icc (-A) A,
          (F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) *
              fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
                (ρ ((x : ℂ) + (ε : ℂ) * I) - w₀) -
           F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) *
              fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
                (ρ ((x : ℂ) - (ε : ℂ) * I) - w₀)))
      have hg_diff_int : IntegrableOn g_diff (Icc η (2 * η)) volume := by
        refine (hg_top_out.sub hg_bot_out).congr ?_
        filter_upwards [hg_top_ae, hg_bot_ae] with ε htp hbm
        change (∫ x in Icc (-A) A, _) - (∫ x in Icc (-A) A, _) = g_diff ε
        rw [← integral_sub htp hbm]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        simp [sub_eq_add_neg]
      have hLHS_eq : (η : ℂ)⁻¹ * (∫ ε in Icc η (2 * η), g_diff ε) - J =
          (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η), (g_diff ε - J) := by
        conv_lhs => rw [hJ_avg]
        rw [← mul_sub, ← integral_sub hg_diff_int (integrableOn_const measure_Icc_lt_top.ne)]
      -- Slicewise norm bound for a.e. `ε ∈ Icc η (2 * η)`.
      let E1 : ℝ → ℝ := fun ε ↦ ∫ x in Icc (-A) A,
        ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 -
          deriv (ρ : ℂ → ℂ) (x : ℂ)‖
      let E2 : ℝ → ℝ := fun ε ↦ ∫ x in Icc (-A) A,
        ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 -
          deriv (ρ : ℂ → ℂ) (x : ℂ)‖
      let E5 : ℝ → ℝ := fun ε ↦ ∫ x in Icc (-A) A,
        ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
          planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖
      let E6 : ℝ → ℝ := fun ε ↦ ∫ x in Icc (-A) A,
        ‖(g_tilde ((x : ℂ) + (ε : ℂ) * I) - g_tilde ((x : ℂ) - (ε : ℂ) * I)) - f x‖
      let Rhs : ℝ → ℝ := fun ε ↦
        M_F * C_K * E1 ε + M_F * C_K * E2 ε + 4 * A * M_F * L * δ_K +
          L * C_K * E5 ε + L * C_K * E6 ε
      have hRhs_int : IntegrableOn Rhs (Icc η (2 * η)) volume := by
        have h1 : IntegrableOn (fun ε ↦ M_F * C_K * E1 ε) (Icc η (2 * η)) volume :=
          (he1_out.congr (ae_of_all _ fun ε ↦ setIntegral_congr_fun measurableSet_Icc
            fun x _ ↦ by simp)).const_mul _
        have h2 : IntegrableOn (fun ε ↦ M_F * C_K * E2 ε) (Icc η (2 * η)) volume :=
          (he2_out.congr (ae_of_all _ fun ε ↦ setIntegral_congr_fun measurableSet_Icc
            fun x _ ↦ by simp)).const_mul _
        exact (((h1.add h2).add (integrableOn_const measure_Icc_lt_top.ne)).add
          (he5_out.const_mul _)).add (he6_out.const_mul _)
      have hae_slice : ∀ᵐ ε : ℝ ∂(volume.restrict (Icc η (2 * η))),
          ‖g_diff ε - J‖ ≤ Rhs ε := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          hg_top_ae, hg_bot_ae, he1_ae, he2_ae, he5_ae, he6_ae]
          with ε hεm htp hbm h1x h2x h5x h6x
        have htp' : IntegrableOn (fun x : ℝ ↦
              F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) + (ε : ℂ) * I) - w₀)) (Icc (-A) A) volume :=
          htp.congr (ae_of_all _ fun x ↦ by simp)
        have hbm' : IntegrableOn (fun x : ℝ ↦
              F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) - (ε : ℂ) * I) - w₀)) (Icc (-A) A) volume :=
          hbm.congr (ae_of_all _ fun x ↦ by simp [sub_eq_add_neg])
        have h1x' : IntegrableOn (fun x : ℝ ↦
              ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 -
                deriv (ρ : ℂ → ℂ) (x : ℂ)‖) (Icc (-A) A) volume :=
          h1x.congr (ae_of_all _ fun x ↦ by simp)
        have h2x' : IntegrableOn (fun x : ℝ ↦
              ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 -
                deriv (ρ : ℂ → ℂ) (x : ℂ)‖) (Icc (-A) A) volume :=
          h2x.congr (ae_of_all _ fun x ↦ by simp)
        have hε_pos : 0 < ε := hη_pos.trans_le hεm.1
        have hε_lt_rK : ε < r_K := hεm.2.trans_lt h2η_rK
        have hsub_eq : g_diff ε - J = ∫ x in Icc (-A) A,
            ((F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) + (ε : ℂ) * I) - w₀) -
              F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) - (ε : ℂ) * I) - w₀)) -
              f x * deriv (ρ : ℂ → ℂ) (x : ℂ) / (ρ (x : ℂ) - w₀)) ∂volume :=
          (integral_sub (htp'.sub hbm') hglim_int).symm
        rw [hsub_eq]
        have hpt : ∀ x ∈ Icc (-A) A,
            ‖(F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) + (ε : ℂ) * I) - w₀) -
              F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) *
                fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
                  (ρ ((x : ℂ) - (ε : ℂ) * I) - w₀)) -
              f x * deriv (ρ : ℂ → ℂ) (x : ℂ) / (ρ (x : ℂ) - w₀)‖ ≤
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              2 * M_F * L * δ_K +
              L * C_K * ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
                planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖ +
              L * C_K * ‖(g_tilde ((x : ℂ) + (ε : ℂ) * I) -
                g_tilde ((x : ℂ) - (ε : ℂ) * I)) - f x‖ := fun x hx ↦ by
          set zp : ℂ := (x : ℂ) + (ε : ℂ) * I
          set zm : ℂ := (x : ℂ) - (ε : ℂ) * I
          have hzp_K : zp ∈ K_box := ⟨by simpa [zp] using hx,
            by simp [zp]; constructor <;> linarith [hεm.2, h2η_le]⟩
          have hzm_K : zm ∈ K_box := ⟨by simpa [zm] using hx,
            by simp [zm]; constructor <;> linarith [hεm.2, h2η_le]⟩
          have hx_K : (x : ℂ) ∈ K_box := ⟨by simpa using hx, by simp [hη₀_pos.le]⟩
          have hzp_E : ρ zp ∈ Eᶜ := him_sub (by simp [zp]; linarith)
          have hzm_E : ρ zm ∈ Eᶜ := him_sub (by simp [zm]; linarith)
          have hdp_eq : (x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I = zp := by simp [zp]
          have hdm_eq : (x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I = zm := by
            simp [zm, sub_eq_add_neg]
          rw [hdp_eq, hdm_eq]
          have hrel : F₁ (ρ zp) - F₁ (ρ zm) =
              (g_tilde zp - g_tilde zm) +
                (planarCauchyPompeiu h zp - planarCauchyPompeiu h zm) := by
            have hp := hg_eq zp
            have hm := hg_eq zm
            dsimp only [F₁, Function.comp_apply] at hp hm ⊢
            linear_combination -(hp - hm)
          have htel := pullback_jump_telescope
            (F₁ (ρ zp)) (F₁ (ρ zm)) (fderiv ℝ (ρ : ℂ → ℂ) zp 1) (fderiv ℝ (ρ : ℂ → ℂ) zm 1)
            (deriv (ρ : ℂ → ℂ) (x : ℂ)) (Kfn zp) (Kfn zm) (Kfn (x : ℂ))
            (planarCauchyPompeiu h zp) (planarCauchyPompeiu h zm)
            (g_tilde zp) (g_tilde zm) (f x) hrel
          simp only [div_eq_mul_inv]
          change ‖(F₁ (ρ zp) * fderiv ℝ (ρ : ℂ → ℂ) zp 1 * Kfn zp -
                F₁ (ρ zm) * fderiv ℝ (ρ : ℂ → ℂ) zm 1 * Kfn zm) -
              f x * deriv (ρ : ℂ → ℂ) (x : ℂ) * Kfn (x : ℂ)‖ ≤ _
          rw [htel]
          have hKp_d : ‖Kfn zp - Kfn (x : ℂ)‖ ≤ δ_K := by
            have hd : dist zp (x : ℂ) < r_K := by
              rw [dist_eq_norm, show zp - (x : ℂ) = (ε : ℂ) * I by simp [zp], norm_mul,
                Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
              exact hε_lt_rK
            have h1 := hrK zp hzp_K (x : ℂ) hx_K hd
            rw [dist_eq_norm] at h1
            exact h1.le
          have hKm_d : ‖Kfn zm - Kfn (x : ℂ)‖ ≤ δ_K := by
            have hd : dist zm (x : ℂ) < r_K := by
              rw [dist_eq_norm, show zm - (x : ℂ) = -((ε : ℂ) * I) by simp [zm], norm_neg,
                norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hε_pos.le]
              exact hε_lt_rK
            have h1 := hrK zm hzm_K (x : ℂ) hx_K hd
            rw [dist_eq_norm] at h1
            exact h1.le
          have ht1 : ‖F₁ (ρ zp) * (fderiv ℝ (ρ : ℂ → ℂ) zp 1 -
              deriv (ρ : ℂ → ℂ) (x : ℂ)) * Kfn zp‖ ≤
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ) zp 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ := by
            rw [norm_mul, norm_mul]
            calc ‖F₁ (ρ zp)‖ * ‖fderiv ℝ (ρ : ℂ → ℂ) zp 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ *
                  ‖Kfn zp‖
                ≤ M_F * ‖fderiv ℝ (ρ : ℂ → ℂ) zp 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ * C_K := by
                  gcongr
                  · exact hF₁_bd _ hzp_E
                  · exact hK_bd _ hzp_K
              _ = M_F * C_K * _ := by ring
          have ht2 : ‖F₁ (ρ zm) * (fderiv ℝ (ρ : ℂ → ℂ) zm 1 -
              deriv (ρ : ℂ → ℂ) (x : ℂ)) * Kfn zm‖ ≤
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ) zm 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ := by
            rw [norm_mul, norm_mul]
            calc ‖F₁ (ρ zm)‖ * ‖fderiv ℝ (ρ : ℂ → ℂ) zm 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ *
                  ‖Kfn zm‖
                ≤ M_F * ‖fderiv ℝ (ρ : ℂ → ℂ) zm 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ * C_K := by
                  gcongr
                  · exact hF₁_bd _ hzm_E
                  · exact hK_bd _ hzm_K
              _ = M_F * C_K * _ := by ring
          have ht3 : ‖F₁ (ρ zp) * deriv (ρ : ℂ → ℂ) (x : ℂ) * (Kfn zp - Kfn (x : ℂ))‖ ≤
              M_F * L * δ_K := by
            rw [norm_mul, norm_mul]
            gcongr
            · exact hF₁_bd _ hzp_E
            · exact hd0_le x
          have ht4 : ‖F₁ (ρ zm) * deriv (ρ : ℂ → ℂ) (x : ℂ) * (Kfn zm - Kfn (x : ℂ))‖ ≤
              M_F * L * δ_K := by
            rw [norm_mul, norm_mul]
            gcongr
            · exact hF₁_bd _ hzm_E
            · exact hd0_le x
          have ht5 : ‖(planarCauchyPompeiu h zp - planarCauchyPompeiu h zm) *
              deriv (ρ : ℂ → ℂ) (x : ℂ) * Kfn (x : ℂ)‖ ≤
              L * C_K * ‖planarCauchyPompeiu h zp - planarCauchyPompeiu h zm‖ := by
            rw [norm_mul, norm_mul]
            calc ‖planarCauchyPompeiu h zp - planarCauchyPompeiu h zm‖ *
                  ‖deriv (ρ : ℂ → ℂ) (x : ℂ)‖ * ‖Kfn (x : ℂ)‖
                ≤ ‖planarCauchyPompeiu h zp - planarCauchyPompeiu h zm‖ * L * C_K := by
                  gcongr
                  · exact hd0_le x
                  · exact hK_bd _ hx_K
              _ = L * C_K * _ := by ring
          have ht6 : ‖((g_tilde zp - g_tilde zm) - f x) *
              deriv (ρ : ℂ → ℂ) (x : ℂ) * Kfn (x : ℂ)‖ ≤
              L * C_K * ‖(g_tilde zp - g_tilde zm) - f x‖ := by
            rw [norm_mul, norm_mul]
            calc ‖(g_tilde zp - g_tilde zm) - f x‖ *
                  ‖deriv (ρ : ℂ → ℂ) (x : ℂ)‖ * ‖Kfn (x : ℂ)‖
                ≤ ‖(g_tilde zp - g_tilde zm) - f x‖ * L * C_K := by
                  gcongr
                  · exact hd0_le x
                  · exact hK_bd _ hx_K
              _ = L * C_K * _ := by ring
          have htri : ∀ a b c d e q : ℂ,
              ‖a - b + c - d + e + q‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖q‖ := by
            intro a b c d e q
            calc ‖a - b + c - d + e + q‖
                ≤ ‖a - b + c - d + e‖ + ‖q‖ := norm_add_le _ _
              _ ≤ (‖a - b + c - d‖ + ‖e‖) + ‖q‖ := add_le_add (norm_add_le _ _) le_rfl
              _ ≤ ((‖a - b + c‖ + ‖d‖) + ‖e‖) + ‖q‖ :=
                  add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
              _ ≤ (((‖a - b‖ + ‖c‖) + ‖d‖) + ‖e‖) + ‖q‖ :=
                  add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
              _ ≤ ((((‖a‖ + ‖b‖) + ‖c‖) + ‖d‖) + ‖e‖) + ‖q‖ :=
                  add_le_add (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl)
                    le_rfl) le_rfl) le_rfl
              _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖q‖ := by ring
          exact (htri _ _ _ _ _ _).trans (by linarith [ht1, ht2, ht3, ht4, ht5, ht6])
        have h1x_m : IntegrableOn (fun x : ℝ ↦
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖)
              (Icc (-A) A) volume := h1x'.const_mul _
        have h2x_m : IntegrableOn (fun x : ℝ ↦
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖)
              (Icc (-A) A) volume := h2x'.const_mul _
        have hcx_m : IntegrableOn (fun _ : ℝ ↦ 2 * M_F * L * δ_K) (Icc (-A) A) volume :=
          integrableOn_const measure_Icc_lt_top.ne
        have h5x_m : IntegrableOn (fun x : ℝ ↦
              L * C_K * ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
                planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖) (Icc (-A) A) volume :=
          h5x.const_mul _
        have h6x_m : IntegrableOn (fun x : ℝ ↦
              L * C_K * ‖(g_tilde ((x : ℂ) + (ε : ℂ) * I) -
                g_tilde ((x : ℂ) - (ε : ℂ) * I)) - f x‖) (Icc (-A) A) volume :=
          h6x.const_mul _
        have h12x : IntegrableOn (fun x : ℝ ↦
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖)
              (Icc (-A) A) volume := h1x_m.add h2x_m
        have h12cx : IntegrableOn (fun x : ℝ ↦
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              2 * M_F * L * δ_K) (Icc (-A) A) volume := h12x.add hcx_m
        have h12c5x : IntegrableOn (fun x : ℝ ↦
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              2 * M_F * L * δ_K +
              L * C_K * ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
                planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖) (Icc (-A) A) volume :=
          h12cx.add h5x_m
        have hrhs_x_int : IntegrableOn (fun x : ℝ ↦
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              M_F * C_K * ‖fderiv ℝ (ρ : ℂ → ℂ)
                  ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1 - deriv (ρ : ℂ → ℂ) (x : ℂ)‖ +
              2 * M_F * L * δ_K +
              L * C_K * ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
                planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖ +
              L * C_K * ‖(g_tilde ((x : ℂ) + (ε : ℂ) * I) -
                g_tilde ((x : ℂ) - (ε : ℂ) * I)) - f x‖) (Icc (-A) A) volume :=
          h12c5x.add h6x_m
        calc ‖∫ x in Icc (-A) A, _ ∂volume‖
            ≤ ∫ x in Icc (-A) A, ‖_‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Icc (-A) A, _ ∂volume :=
              setIntegral_mono_on ((htp'.sub hbm').sub hglim_int).norm hrhs_x_int
                measurableSet_Icc hpt
          _ = Rhs ε := by
              rw [integral_add h12c5x h6x_m, integral_add h12cx h5x_m,
                integral_add h12x hcx_m, integral_add h1x_m h2x_m,
                setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith),
                integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
              dsimp only [Rhs, E1, E2, E5, E6]
              ring
      have hbd_e : ∀ (g_int : ℝ → ℝ) (b : ℝ), (∀ ε, 0 ≤ g_int ε) →
          dist (η⁻¹ * ∫ ε in Icc η (2 * η), g_int ε) 0 < b →
          η⁻¹ * ∫ ε in Icc η (2 * η), g_int ε < b := fun g_int b hnn hd ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Icc fun ε _ ↦ hnn ε))] at hd
        exact hd
      have hA1_lt : η⁻¹ * ∫ ε in Icc η (2 * η), E1 ε < δ / (5 * M_F * C_K) :=
        hbd_e E1 _ (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _) hdpos
      have hA2_lt : η⁻¹ * ∫ ε in Icc η (2 * η), E2 ε < δ / (5 * M_F * C_K) :=
        hbd_e E2 _ (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _) hdneg
      have hA5_lt : η⁻¹ * ∫ ε in Icc η (2 * η), E5 ε < δ / (5 * L * C_K) :=
        hbd_e E5 _ (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _) hpomp
      have hA6_lt : η⁻¹ * ∫ ε in Icc η (2 * η), E6 ε < δ / (5 * L * C_K) :=
        hbd_e E6 _ (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _) hpois
      have h1i : IntegrableOn (fun ε ↦ M_F * C_K * E1 ε) (Icc η (2 * η)) volume :=
        (he1_out.congr (ae_of_all _ fun ε ↦ setIntegral_congr_fun measurableSet_Icc
          fun x _ ↦ by simp)).const_mul _
      have h2i : IntegrableOn (fun ε ↦ M_F * C_K * E2 ε) (Icc η (2 * η)) volume :=
        (he2_out.congr (ae_of_all _ fun ε ↦ setIntegral_congr_fun measurableSet_Icc
          fun x _ ↦ by simp)).const_mul _
      have h5i : IntegrableOn (fun ε ↦ L * C_K * E5 ε) (Icc η (2 * η)) volume :=
        he5_out.const_mul _
      have h6i : IntegrableOn (fun ε ↦ L * C_K * E6 ε) (Icc η (2 * η)) volume :=
        he6_out.const_mul _
      have hci : IntegrableOn (fun _ : ℝ ↦ 4 * A * M_F * L * δ_K) (Icc η (2 * η)) volume :=
        integrableOn_const measure_Icc_lt_top.ne
      have h12i : IntegrableOn (fun ε ↦ M_F * C_K * E1 ε + M_F * C_K * E2 ε)
          (Icc η (2 * η)) volume := h1i.add h2i
      have h12ci : IntegrableOn (fun ε ↦
          M_F * C_K * E1 ε + M_F * C_K * E2 ε + 4 * A * M_F * L * δ_K)
          (Icc η (2 * η)) volume := h12i.add hci
      have h12c5i : IntegrableOn (fun ε ↦
          M_F * C_K * E1 ε + M_F * C_K * E2 ε + 4 * A * M_F * L * δ_K + L * C_K * E5 ε)
          (Icc η (2 * η)) volume := h12ci.add h5i
      rw [dist_eq_norm]
      change ‖(η : ℂ)⁻¹ * (∫ ε in Icc η (2 * η), g_diff ε) - J‖ < δ
      rw [hLHS_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      calc η⁻¹ * ‖∫ ε in Icc η (2 * η), (g_diff ε - J)‖
          ≤ η⁻¹ * ∫ ε in Icc η (2 * η), ‖g_diff ε - J‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ η⁻¹ * ∫ ε in Icc η (2 * η), Rhs ε :=
            mul_le_mul_of_nonneg_left (integral_mono_ae
              (hg_diff_int.sub (integrableOn_const measure_Icc_lt_top.ne)).norm hRhs_int hae_slice)
              (by positivity)
        _ = M_F * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E1 ε) +
            M_F * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E2 ε) +
            4 * A * M_F * L * δ_K +
            L * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E5 ε) +
            L * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E6 ε) := by
            dsimp only [Rhs]
            rw [integral_add h12c5i h6i, integral_add h12ci h5i,
              integral_add h12i hci, integral_add h1i h2i,
              setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), show (2 * η - η : ℝ) = η by ring,
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
            have hηc : η⁻¹ * (η * (4 * A * M_F * L * δ_K)) = 4 * A * M_F * L * δ_K := by
              rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
            linear_combination hηc
        _ < M_F * C_K * (δ / (5 * M_F * C_K)) +
            M_F * C_K * (δ / (5 * M_F * C_K)) +
            δ / 5 +
            L * C_K * (δ / (5 * L * C_K)) +
            L * C_K * (δ / (5 * L * C_K)) := by
            have ht1 : M_F * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E1 ε) <
                M_F * C_K * (δ / (5 * M_F * C_K)) :=
              mul_lt_mul_of_pos_left hA1_lt (by positivity)
            have ht2 : M_F * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E2 ε) <
                M_F * C_K * (δ / (5 * M_F * C_K)) :=
              mul_lt_mul_of_pos_left hA2_lt (by positivity)
            have ht3 : 4 * A * M_F * L * δ_K < δ / 5 := by
              dsimp only [δ_K]
              have hden : 0 < 20 * (A * M_F * L) + 1 := by positivity
              rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 5)]
              nlinarith
            have ht4 : L * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E5 ε) <
                L * C_K * (δ / (5 * L * C_K)) :=
              mul_lt_mul_of_pos_left hA5_lt (by positivity)
            have ht5 : L * C_K * (η⁻¹ * ∫ ε in Icc η (2 * η), E6 ε) <
                L * C_K * (δ / (5 * L * C_K)) :=
              mul_lt_mul_of_pos_left hA6_lt (by positivity)
            linarith
        _ = δ := by
            have hmc : M_F * C_K * (δ / (5 * M_F * C_K)) = δ / 5 := by
              calc M_F * C_K * (δ / (5 * M_F * C_K))
                  = (M_F * C_K) * δ / ((M_F * C_K) * 5) := by ring
                _ = δ / 5 := mul_div_mul_left δ 5 (mul_ne_zero hMF_pos.ne' hCK_pos.ne')
            have hlc : L * C_K * (δ / (5 * L * C_K)) = δ / 5 := by
              calc L * C_K * (δ / (5 * L * C_K))
                  = (L * C_K) * δ / ((L * C_K) * 5) := by ring
                _ = δ / 5 := mul_div_mul_left δ 5 (mul_ne_zero hL_pos.ne' hCK_pos.ne')
            rw [hmc, hlc]; ring
    have heq_pi : F₁ w₀ * (2 * Real.pi * I) = (2 * Real.pi * I) * offCurveCauchyIntegral E φ_F w₀ :=
      (tendsto_nhds_unique htend_stokes htend_J).trans hJ_eq
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [mul_comm] at heq_pi
    have hF1_eq : F₁ w₀ = offCurveCauchyIntegral E φ_F w₀ := mul_left_cancel₀ h2pi heq_pi
    exact eq_add_of_sub_eq' (by simpa [F₁, w₀] using hF1_eq)
  -- Density extension from `{ρ z₀ | z₀.im ≠ 0}` to all `w₀ ∈ Eᶜ`.
  have hfin_E : IsFiniteMeasure (curveArcLengthMeasure E) := by
    rw [curveArcLengthMeasure_eq_map_withDensity hL hbilip (fun t ↦ (hdiff t).1) hE_comp hE_sub]
    have hγc : Continuous (fun t : ℝ ↦ ρ (t : ℂ)) := ρ.continuous.comp Complex.continuous_ofReal
    refine ⟨?_⟩
    rw [Measure.map_apply hγc.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ t in {t : ℝ | ρ (t : ℂ) ∈ E}, ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ₑ
        ≤ ∫⁻ _ in S₀, ENNReal.ofReal L :=
          setLIntegral_mono' hS₀_meas fun t _ ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd0_le t)
      _ = ENNReal.ofReal L * volume S₀ := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcompS.measure_lt_top
  intro w₀ hw₀
  have hnhds : Eᶜ ∈ 𝓝 w₀ := hE_comp.isClosed.isOpen_compl.mem_nhds hw₀
  let z₀ : ℂ := ρ.symm w₀
  let seq_z : ℕ → ℂ := fun k ↦ z₀ + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I
  let seq_w : ℕ → ℂ := fun k ↦ ρ (seq_z k)
  have hinv_I : Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
  have hseq_z : Tendsto seq_z atTop (𝓝 z₀) := by
    simpa [seq_z] using tendsto_const_nhds.add hinv_I
  have hseq_w : Tendsto seq_w atTop (𝓝 w₀) := by
    have h1 : Tendsto (fun k ↦ ρ (seq_z k)) atTop (𝓝 (ρ z₀)) :=
      (ρ.continuous.continuousAt (x := z₀)).tendsto.comp hseq_z
    rwa [show ρ z₀ = w₀ from ρ.apply_symm_apply w₀] at h1
  have hev_im : ∀ᶠ k : ℕ in atTop, (seq_z k).im ≠ 0 := by
    by_cases hzim : z₀.im = 0
    · exact .of_forall fun k ↦ by
        rw [show (seq_z k).im = ((k : ℝ) + 1)⁻¹ by
          simp only [seq_z, Complex.add_im, hzim, zero_add, Complex.mul_I_im,
            Complex.ofReal_re]]
        positivity
    · exact (Complex.continuous_im.continuousAt.tendsto.comp hseq_z).eventually_ne hzim
  have hF_lim : Tendsto (fun k ↦ F (seq_w k)) atTop (𝓝 (F w₀)) :=
    (hF.differentiableOn.differentiableAt hnhds).continuousAt.tendsto.comp hseq_w
  have hC_lim : Tendsto (fun k ↦ limitAtInfty F + offCurveCauchyIntegral E φ_F (seq_w k))
      atTop (𝓝 (limitAtInfty F + offCurveCauchyIntegral E φ_F w₀)) :=
    tendsto_const_nhds.add
      (((differentiableOn_offCurveCauchyIntegral_compl hE_comp.isClosed
        (hφ_memLp.integrable le_top)).differentiableAt hnhds).continuousAt.tendsto.comp hseq_w)
  exact tendsto_nhds_unique hF_lim
    (hC_lim.congr' (by filter_upwards [hev_im] with k hk; exact (hEq_off_real (seq_z k) hk).symm))

end SemmesJumpIdentification

end Complex
