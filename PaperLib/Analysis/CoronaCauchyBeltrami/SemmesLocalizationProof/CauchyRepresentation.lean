module

public import PaperLib.Analysis.Complex.UniformTWB
public import PaperLib.Analysis.Complex.PlanarCauchyPompeiu
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCorona

import PaperLib.Analysis.Complex.ContourCauchyArea
import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.ChordArcRep
import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.KernelIdentity
import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.SingularTwbBound
import PaperLib.Analysis.CoronaCauchyBeltrami.TwbChordArc
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Proof of Semmes's Beltrami–Cauchy Jump Representation (under standard Lean axioms)

This module proves `Complex.semmes_beltrami_cauchyRepresentation_proof`, the (Lean with standard
axioms) realization
of Semmes's Beltrami–Cauchy jump representation theorem
(`Complex.semmes_beltrami_cauchyRepresentation`, Semmes 1988): for every compactly supported
$k$-Beltrami solution $\rho : \mathbb{C} \simeq \mathbb{C}$ conformal at $\infty$ whose
dilatation $\mu$ satisfies uniform singular-integral TWB real-axis integrability
(`Complex.SatisfiesUniformSingularTWB`), and every compact set $E \subseteq \rho(\mathbb{R})$ of
positive $\mathcal{H}^1$-measure, there exists $C_S \ge 1$ such that every $F \in H^\infty(E^c)$
admits a bounded Cauchy decomposition across $E$ and a pullback function
$\tilde g \in H^\infty((\rho^{-1}(E))^c)$ with rotated jump density
$\psi_F(z) = \varphi_F(\rho(z)) \cdot \|\rho'(z)\| / \rho'(z)$, uniform sup-norm bound
$\|\tilde g\|_{H^\infty} \le C_S \|F\|_{H^\infty}$, and exact planar Cauchy–Pompeiu residual
$(F \circ \rho)(z_0) - \tilde g(z_0) = \mathcal{P}(\mu \, \partial_z(F \circ \rho))(z_0)$ for
every $z_0 \in (\rho^{-1}(E))^c$.

## Proof outline

1. Extract the uniform radial bi-Lipschitz constants $(c_1, c_2)$ via
   `Complex.exists_uniform_radial_biLipschitz`, the $L$-chord-arc parameterization $\gamma$ and
   real-axis complex differentiability via
   `Complex.teichmullerWittichBelinskii_biLipschitz_chordArc_proof`,
   and Ahlfors–David $1$-regularity of $\rho(\mathbb{R})$ with constant $D = 2 L^2$.
2. Obtain a bounded Cauchy jump density $\varphi_F \in L^\infty(\sigma_E)$ for $G = F - F(\infty)$
   from `Complex.exists_bounded_cauchy_rep_chordArc`, and rotate it by the inverse unit curve
   tangent to form $f(\zeta) = \varphi_F(\zeta) \cdot \tau(\mathrm{Re}(\rho^{-1}(\zeta)))^{-1}$,
   so that $\mathcal{C}^{\mathrm{or}}_E f = \mathcal{C}_E \varphi_F = G$ on $E^c$ while
   $(f \circ \rho) = \psi_F$ on $\rho^{-1}(E)$.
3. Apply `Complex.contourCauchyIntegral_comp_sub_offCurveCauchyIntegral_eq_planarCauchyPompeiu` and
   local equality of $(F \circ \rho) - F(\infty)$ with $\mathcal{C}^{\mathrm{or}}_E f \circ \rho$
   on the open set $(\rho^{-1}(E))^c$ to obtain the exact planar Cauchy–Pompeiu identity and
   integrability for every $z_0 \in (\rho^{-1}(E))^c$.
4. Combine Cauchy's off-curve derivative bound
   `PaperLib.Complex.norm_deriv_le_div_infDist_of_isBoundedOn_compl`, the distance bound
   `PaperLib.Complex.infDist_qcRealCurve_bounds`, and the global weighted singular TWB estimate
   `Complex.exists_weighted_cauchyPompeiu_bound_of_singularTWB` to bound
   $\|(F \circ \rho)(z_0) - \tilde g(z_0)\|$ and hence $\|\tilde g\|_{H^\infty}$ by
   $C_S \|F\|_{H^\infty}$.

## Main declarations

- `Complex.semmes_beltrami_cauchyRepresentation_proof`
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace Complex

open PaperLib.Complex

section SemmesCauchyRepresentationProof

private lemma memLp_top_ofReal_image_of_memLp_top_real {s : Set ℝ} (hs : MeasurableSet s)
    {ψ : ℂ → ℂ} (hψ_real : MemLp (fun t : ℝ ↦ ψ (t : ℂ)) ⊤ (volume.restrict s)) :
    MemLp ψ ⊤ (curveArcLengthMeasure (Complex.ofReal '' s)) := by
  have hemb := Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  rw [← curveArcLengthMeasure_ofReal_image hs]
  rcases hψ_real.aestronglyMeasurable with ⟨g, hg_sm, hg_ae⟩
  have hsm_comp : StronglyMeasurable (fun z : ℂ ↦ g z.re) :=
    hg_sm.comp_measurable Complex.continuous_re.measurable
  have hae_eq : ψ =ᵐ[Measure.map Complex.ofReal (volume.restrict s)] fun z : ℂ ↦ g z.re := by
    rw [Filter.EventuallyEq, hemb.ae_map_iff]
    filter_upwards [hg_ae] with t ht
    simpa using ht
  have haesm : AEStronglyMeasurable ψ (Measure.map Complex.ofReal (volume.restrict s)) :=
    ⟨fun z ↦ g z.re, hsm_comp, hae_eq⟩
  set M : ℝ := (eLpNormEssSup (fun t : ℝ ↦ ψ (t : ℂ)) (volume.restrict s)).toReal
  have hess_lt : eLpNormEssSup (fun t : ℝ ↦ ψ (t : ℂ)) (volume.restrict s) < ⊤ := by
    have hlt := hψ_real.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hψ_real.aestronglyMeasurable] at hlt
  have hbound : ∀ᵐ z ∂Measure.map Complex.ofReal (volume.restrict s), ‖ψ z‖ ≤ M := by
    rw [hemb.ae_map_iff]
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun t : ℝ ↦ ψ (t : ℂ)) (volume.restrict s)]
      with t ht
    have hto := ENNReal.toReal_mono hess_lt.ne ht
    rwa [toReal_eNorm] at hto
  exact memLp_top_of_bound haesm M hbound

private lemma planarWirtingerDeriv_congr_of_sub_const_eventuallyEq {f g : ℂ → ℂ} {c z : ℂ}
    (hev : (fun w ↦ f w - c) =ᶠ[𝓝 z] g) :
    planarWirtingerDeriv f z = planarWirtingerDeriv g z := by
  rw [← planarWirtingerDeriv_sub_const f c z, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hev.fderiv_eq]

/-- Pure-proof under standard Lean axioms of Semmes's Beltrami–Cauchy jump representation theorem
(`Complex.semmes_beltrami_cauchyRepresentation`): for every compactly supported $k$-Beltrami
solution $\rho : \mathbb{C} \simeq \mathbb{C}$ conformal at $\infty$ for a dilatation $\mu$
satisfying uniform singular-integral TWB real-axis integrability, and every compact
$E \subseteq \rho(\mathbb{R})$ with $\mathcal{H}^1(E) > 0$, there exists $C_S \ge 1$ such that
every $F \in H^\infty(E^c)$ admits a bounded Cauchy decomposition $(F, \varphi_F, F(\infty))$
across $E$ and a pullback holomorphic function $\tilde g \in H^\infty((\rho^{-1}(E))^c)$ with
bounded Cauchy decomposition $(\tilde g, \psi_F, F(\infty))$ for
$\psi_F(z) = \varphi_F(\rho(z)) \cdot \|\rho'(z)\| / \rho'(z)$, uniform norm bound
$\|\tilde g\|_{H^\infty} \le C_S \|F\|_{H^\infty}$, and exact planar Cauchy–Pompeiu identity
$(F \circ \rho)(z_0) - \tilde g(z_0) = \mathcal{P}(\mu \, \partial_z(F \circ \rho))(z_0)$ for
every $z_0 \in (\rho^{-1}(E))^c$. -/
theorem semmes_beltrami_cauchyRepresentation_proof
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    (hE_pos : 0 < (μH[1] : Measure ℂ) E) :
    ∃ C_S : ℝ, 1 ≤ C_S ∧
      ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
        ∃ φ_F g_tilde : ℂ → ℂ,
          HasBoundedCauchyDecomposition E F φ_F (limitAtInfty F) ∧
          IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde ∧
          HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde
            (fun z : ℂ ↦
              φ_F (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z))
            (limitAtInfty F) ∧
          BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤
            C_S * BoundedHolomorphicAlg.supNorm Eᶜ F ∧
          ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
            Integrable
              (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀)) volume ∧
            (F ∘ ρ) z₀ - g_tilde z₀ =
              planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀ := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have ⟨M_sing, hM_sing_pos, hTWB_sing⟩ := hTWB
  have hTWB_plain : SatisfiesUniformTWB μ :=
    hTWB.satisfiesUniformTWB hρ.isCompactBeltramiCoeff.aestronglyMeasurable
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrad⟩ := exists_uniform_radial_biLipschitz hρ hTWB_plain
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨L, hL, _, hd_real, γ, hγ, hrange⟩ :=
    teichmullerWittichBelinskii_biLipschitz_chordArc_proof hρ hTWB_plain
  set Γ : Set ℂ := ρ '' (Complex.ofReal '' Set.univ)
  set D : ℝ := 2 * L ^ 2
  have hD : 1 ≤ D := by dsimp only [D]; nlinarith
  have hAD_range : IsAhlforsDavidOneRegularSet D (Set.range γ) :=
    isAhlforsDavidOneRegularSet_of_isChordArcCurveParam hγ
  obtain ⟨C_D, _, hrep_E⟩ :=
    exists_bounded_cauchy_rep_chordArc hD hL hγ hAD_range hE_comp (hrange ▸ hE_sub)
  obtain ⟨C₁, C₂, hC₁, hC₂, hglob⟩ :=
    exists_weighted_cauchyPompeiu_bound_of_singularTWB hk hc₂
  set B₀ : ℝ := C₁ * M_sing + C₂
  have hB₀_pos : 0 < B₀ := by positivity
  set C_S : ℝ := 1 + Real.pi⁻¹ * c₁⁻¹ * B₀
  have hCS_ge1 : 1 ≤ C_S := by
    dsimp only [C_S]
    linarith [show 0 < Real.pi⁻¹ * c₁⁻¹ * B₀ by positivity]
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hE_pos
  let ρR : ℝ → ℂ := fun u ↦ ρ (u : ℂ)
  have hρR_hasDeriv : ∀ t : ℝ, HasDerivAt ρR (deriv (ρ : ℂ → ℂ) (t : ℂ)) t :=
    fun t ↦ (hd_real t).1.hasDerivAt.comp_ofReal
  have hρR_deriv_eq : ∀ t : ℝ, deriv ρR t = deriv (ρ : ℂ → ℂ) (t : ℂ) :=
    fun t ↦ (hρR_hasDeriv t).deriv
  have hρR_diff : ∀ t : ℝ, DifferentiableAt ℝ ρR t :=
    fun t ↦ (hρR_hasDeriv t).differentiableAt
  have hρR_ne : ∀ t : ℝ, deriv ρR t ≠ 0 := fun t ↦ hρR_deriv_eq t ▸ (hd_real t).2
  have hρR_bounds : ∀ t : ℝ, c₁ ≤ ‖deriv ρR t‖ ∧ ‖deriv ρR t‖ ≤ c₂ :=
    norm_deriv_rho_ofReal_bounds hrad hρR_diff
  have htan_norm : ∀ x : ℝ, ‖unitCurveTangent ρ x‖ = 1 :=
    fun x ↦ norm_unitCurveTangent (hρR_ne x)
  have htan_ne : ∀ x : ℝ, unitCurveTangent ρ x ≠ 0 :=
    fun x ↦ norm_ne_zero_iff.mp (by rw [htan_norm x]; exact one_ne_zero)
  have htan_meas : Measurable (fun ζ : ℂ ↦ unitCurveTangent ρ (ρ.symm ζ).re) := by
    have hm1 : Measurable (fun t : ℝ ↦ deriv ρR t) := measurable_deriv ρR
    exact (hm1.div (Complex.continuous_ofReal.measurable.comp hm1.norm)).comp
      (Complex.continuous_re.measurable.comp ρ.symm.continuous.measurable)
  let s : Set ℝ := Complex.ofReal ⁻¹' (ρ ⁻¹' E)
  have hpre_comp : IsCompact (ρ ⁻¹' E) := ρ.isCompact_preimage.mpr hE_comp
  have hs_comp : IsCompact s :=
    Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hpre_comp
  have hs_meas : MeasurableSet s := hs_comp.isClosed.measurableSet
  have hpre_eq : ρ ⁻¹' E = Complex.ofReal '' s := by
    ext z
    refine ⟨fun hz ↦ ?_, fun ⟨t, ht, htz⟩ ↦ htz ▸ ht⟩
    rcases hE_sub hz with ⟨_, ⟨t, -, rfl⟩, hρt⟩
    have hzt : z = (t : ℂ) := ρ.injective hρt.symm
    subst hzt
    exact ⟨t, hz, rfl⟩
  have hE_eq : E = ρ '' (Complex.ofReal '' s) := by
    rw [← hpre_eq, Set.image_preimage_eq E ρ.surjective]
  have hσE_fin : IsFiniteMeasure (curveArcLengthMeasure E) := by
    refine ⟨?_⟩
    rw [curveArcLengthMeasure_univ]
    obtain ⟨R, hR⟩ := hE_comp.isBounded.subset_closedBall (0 : ℂ)
    have hR_pos : 0 < max R 0 + 1 := by positivity
    have hsub : E ⊆ Set.range γ ∩ Metric.ball (0 : ℂ) (max R 0 + 1) := fun z hz ↦
      ⟨hrange ▸ hE_sub hz, Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp (hR hz)) (by linarith [le_max_left R 0]))⟩
    calc (μH[1] : Measure ℂ) E
        ≤ (μH[1] : Measure ℂ) (Set.range γ ∩ Metric.ball (0 : ℂ) (max R 0 + 1)) :=
          measure_mono hsub
      _ = curveArcLengthMeasure (Set.range γ) (Metric.ball (0 : ℂ) (max R 0 + 1)) := by
          rw [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_ball, Set.inter_comm]
      _ ≤ ENNReal.ofReal (64 * D * (max R 0 + 1)) :=
          curveArcLengthMeasure_ball_le hAD_range 0 hR_pos.le
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hσpre_fin : IsFiniteMeasure (curveArcLengthMeasure (ρ ⁻¹' E)) := by
    refine ⟨?_⟩
    rw [hpre_eq, ← curveArcLengthMeasure_ofReal_image hs_meas,
      Measure.map_apply Complex.continuous_ofReal.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ]
    exact hs_comp.measure_lt_top
  have hqc_diff_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
  refine ⟨C_S, hCS_ge1, fun F hF ↦ ?_⟩
  set c : ℂ := limitAtInfty F
  let G : ℂ → ℂ := fun w ↦ F w - c
  set M_F : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ F
  have hMF_nn : 0 ≤ M_F := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ F
  have hF_bdd : ∀ w ∈ Eᶜ, ‖F w‖ ≤ M_F := fun w hw ↦
    BoundedHolomorphicAlg.norm_apply_le_supNorm hF hw
  have hG : IsBoundedHolomorphicOn Eᶜ G := hF.sub (isBoundedHolomorphicOn_const Eᶜ c)
  have hG0 : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa [G, c] using (tendsto_cocompact_limitAtInfty hE_comp hF).sub_const c
  obtain ⟨φ_F, hφ_memLp, _, hG_eq⟩ := hrep_E G hG hG0
  have hdec_F : HasBoundedCauchyDecomposition E F φ_F c := by
    refine ⟨hφ_memLp, fun w hw ↦ ?_⟩
    have hGw := hG_eq w hw
    dsimp only [G] at hGw
    linear_combination hGw
  let f : ℂ → ℂ := fun ζ ↦ φ_F ζ * (unitCurveTangent ρ (ρ.symm ζ).re)⁻¹
  let ψ_F : ℂ → ℂ :=
    fun z ↦ φ_F (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z)
  let g_tilde : ℂ → ℂ := fun z ↦ c + offCurveCauchyIntegral (ρ ⁻¹' E) ψ_F z
  have hf_mul_tan : (fun ζ ↦ f ζ * unitCurveTangent ρ (ρ.symm ζ).re) = φ_F := by
    ext ζ
    dsimp only [f]
    rw [mul_assoc, inv_mul_cancel₀ (htan_ne (ρ.symm ζ).re), mul_one]
  have hcontour_eq :
      ∀ w : ℂ, contourCauchyIntegral ρ E f w = offCurveCauchyIntegral E φ_F w :=
    fun w ↦ by rw [contourCauchyIntegral_apply, hf_mul_tan]
  have hf_memLp : MemLp f ⊤ (curveArcLengthMeasure E) := by
    set M_φ : ℝ := (eLpNormEssSup φ_F (curveArcLengthMeasure E)).toReal
    have hess_lt : eLpNormEssSup φ_F (curveArcLengthMeasure E) < ⊤ := by
      have hlt := hφ_memLp.eLpNorm_lt_top
      rwa [eLpNorm_exponent_top hφ_memLp.aestronglyMeasurable] at hlt
    have hf_sm : AEStronglyMeasurable f (curveArcLengthMeasure E) :=
      hφ_memLp.aestronglyMeasurable.mul htan_meas.inv.aestronglyMeasurable
    refine memLp_top_of_bound hf_sm M_φ ?_
    filter_upwards [eNorm_ae_le_eLpNormEssSup φ_F (curveArcLengthMeasure E)] with ζ hζ
    have hφ_le : ‖φ_F ζ‖ ≤ M_φ := by
      have hto := ENNReal.toReal_mono hess_lt.ne hζ
      rwa [toReal_eNorm] at hto
    dsimp only [f]
    rw [norm_mul, norm_inv, htan_norm (ρ.symm ζ).re, inv_one, mul_one]
    exact hφ_le
  have hf_int : Integrable f (curveArcLengthMeasure E) := hf_memLp.integrable le_top
  have hf_comp_eq_ψ : ∀ z ∈ ρ ⁻¹' E, (f ∘ ρ) z = ψ_F z := by
    intro z hz
    rw [hpre_eq] at hz
    rcases hz with ⟨t, -, rfl⟩
    simp only [Function.comp_apply, f, ψ_F, Homeomorph.symm_apply_apply, Complex.ofReal_re,
      unitCurveTangent_apply, inv_div]
    change φ_F (ρ (t : ℂ)) * ((‖deriv ρR t‖ : ℂ) / deriv ρR t) = _
    rw [hρR_deriv_eq t]
  have hf_comp_ae_ψ : (f ∘ ρ) =ᵐ[curveArcLengthMeasure (ρ ⁻¹' E)] ψ_F := by
    rw [curveArcLengthMeasure_def]
    filter_upwards [ae_restrict_mem hpre_comp.isClosed.measurableSet] with z hz
    exact hf_comp_eq_ψ z hz
  have hoff_pre_eq : ∀ z₀ : ℂ,
      offCurveCauchyIntegral (ρ ⁻¹' E) (f ∘ ρ) z₀ =
        offCurveCauchyIntegral (ρ ⁻¹' E) ψ_F z₀ := by
    intro z₀
    rw [offCurveCauchyIntegral_apply, offCurveCauchyIntegral_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf_comp_ae_ψ] with z hz
    rw [hz]
  have hψ_memLp : MemLp ψ_F ⊤ (curveArcLengthMeasure (ρ ⁻¹' E)) := by
    have hf_re_ae :
        (fun ζ ↦ f (ρ ((ρ.symm ζ).re : ℂ))) =ᵐ[curveArcLengthMeasure E] f := by
      rw [curveArcLengthMeasure_def]
      filter_upwards [ae_restrict_mem hE_comp.isClosed.measurableSet] with ζ hζ
      rw [hE_eq] at hζ
      rcases hζ with ⟨_, ⟨t, -, rfl⟩, rfl⟩
      simp
    have hmem_re :
        MemLp (fun ζ ↦ f (ρ ((ρ.symm ζ).re : ℂ))) ⊤ (curveArcLengthMeasure E) :=
      hf_memLp.ae_eq hf_re_ae.symm
    have hmem_s : MemLp (fun t : ℝ ↦ f (ρ (t : ℂ))) ⊤ (volume.restrict s) :=
      (memLp_top_comp_curveArcLengthMeasure_iff hs_meas hc₁ (fun t _ ↦ hρR_diff t)
        (fun t _ ↦ hρR_bounds t) (fun t : ℝ ↦ f (ρ (t : ℂ)))).mp (hE_eq ▸ hmem_re)
    have hψ_s : MemLp (fun t : ℝ ↦ ψ_F (t : ℂ)) ⊤ (volume.restrict s) := by
      refine hmem_s.ae_eq ?_
      filter_upwards [ae_restrict_mem hs_meas] with t ht
      exact hf_comp_eq_ψ (t : ℂ) ht
    rw [hpre_eq]
    exact memLp_top_ofReal_image_of_memLp_top_real hs_meas hψ_s
  have hψ_int : Integrable ψ_F (curveArcLengthMeasure (ρ ⁻¹' E)) :=
    hψ_memLp.integrable le_top
  have hdec_g : HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde ψ_F c :=
    ⟨hψ_memLp, fun _ _ ↦ rfl⟩
  have hg_diff : DifferentiableOn ℂ g_tilde (ρ ⁻¹' E)ᶜ :=
    (differentiableOn_const c).add
      (differentiableOn_offCurveCauchyIntegral_compl hpre_comp.isClosed hψ_int)
  have hF_sub_c_eq :
      ∀ z ∈ (ρ ⁻¹' E)ᶜ, (F ∘ ρ) z - c = (contourCauchyIntegral ρ E f ∘ ρ) z := by
    intro z hz
    have hρz : ρ z ∈ Eᶜ := hz
    simp only [Function.comp_apply, hcontour_eq]
    exact hG_eq (ρ z) hρz
  have hdz_eq_ae :
      (fun z : ℂ ↦ planarWirtingerDeriv (F ∘ ρ) z) =ᵐ[volume]
        fun z : ℂ ↦ planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z := by
    filter_upwards [ae_im_ne_zero] with z hz_im
    have hz_compl : z ∈ (ρ ⁻¹' E)ᶜ := by
      intro hmem
      rw [hpre_eq] at hmem
      rcases hmem with ⟨t, -, rfl⟩
      exact hz_im (Complex.ofReal_im t)
    have hmem_nhds : (ρ ⁻¹' E)ᶜ ∈ 𝓝 z :=
      hpre_comp.isClosed.isOpen_compl.mem_nhds hz_compl
    exact planarWirtingerDeriv_congr_of_sub_const_eventuallyEq
      (Filter.mem_of_superset hmem_nhds fun w hw ↦ hF_sub_c_eq w hw)
  have hres : ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
      Integrable (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀)) volume ∧
      (F ∘ ρ) z₀ - g_tilde z₀ =
        planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀ := by
    intro z₀ hz₀
    obtain ⟨hint_cf, heq_cf⟩ :=
      contourCauchyIntegral_comp_sub_offCurveCauchyIntegral_eq_planarCauchyPompeiu
        hρ hTWB hE_comp.isClosed hE_sub hf_int hf_memLp hz₀
    have hae_integrand :
        (fun z : ℂ ↦
          μ z * planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z / (z - z₀))
          =ᵐ[volume]
        fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀) :=
      hdz_eq_ae.mono fun z hz ↦ by simp only [hz]
    refine ⟨hint_cf.congr hae_integrand, ?_⟩
    have hlhs : (F ∘ ρ) z₀ - g_tilde z₀ =
        contourCauchyIntegral ρ E f (ρ z₀) -
          offCurveCauchyIntegral (ρ ⁻¹' E) (f ∘ ρ) z₀ := by
      have h1 := hF_sub_c_eq z₀ hz₀
      simp only [Function.comp_apply] at h1 ⊢
      dsimp only [g_tilde]
      rw [hoff_pre_eq z₀]
      linear_combination h1
    rw [hlhs, heq_cf, planarCauchyPompeiu_apply, planarCauchyPompeiu_apply,
      integral_congr_ae hae_integrand]
  have hg_bound : ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ, ‖g_tilde z₀‖ ≤ C_S * M_F := by
    intro z₀ hz₀
    obtain ⟨hint_z₀, heq_z₀⟩ := hres z₀ hz₀
    obtain ⟨hwt_int, hwt_le⟩ :=
      hglob μ ρ hρ (fun t z ↦ (hrad t z).2) M_sing hM_sing_pos hTWB_sing z₀
    have hint_norm :
        Integrable (fun z : ℂ ↦
          ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖) volume :=
      hint_z₀.norm.congr (Eventually.of_forall fun z ↦ norm_div _ _)
    have hpt_ae : ∀ᵐ z : ℂ ∂volume,
        ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖ ≤
          (M_F / c₁) *
            (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) := by
      filter_upwards [ae_im_ne_zero, hqc_diff_ae] with z hz_im hdz
      have hρz_not_E : ρ z ∉ E := fun hmem ↦ by
        rcases hE_sub hmem with ⟨_, ⟨t, -, rfl⟩, hρt⟩
        exact hz_im (by rw [ρ.injective hρt.symm, Complex.ofReal_im])
      have hF_diff_at : DifferentiableAt ℂ F (ρ z) :=
        hF.differentiableOn.differentiableAt (hE_comp.isClosed.isOpen_compl.mem_nhds hρz_not_E)
      rw [planarWirtingerDeriv_comp_of_differentiableAt_left hF_diff_at hdz]
      have hd_le_E : ‖deriv F (ρ z)‖ ≤ M_F / Metric.infDist (ρ z) E :=
        norm_deriv_le_div_infDist_of_isBoundedOn_compl hE_comp.isClosed hE_ne hF.differentiableOn
          hMF_nn hF_bdd hρz_not_E
      have hinf_Γ_le_E : Metric.infDist (ρ z) Γ ≤ Metric.infDist (ρ z) E :=
        Metric.infDist_le_infDist_of_subset hE_sub hE_ne
      have hinf_lb : c₁ * |z.im| ≤ Metric.infDist (ρ z) E :=
        (infDist_qcRealCurve_bounds hc₁.le hrad z).1.trans hinf_Γ_le_E
      have him_pos : 0 < |z.im| := abs_pos.mpr hz_im
      have hc1im_pos : 0 < c₁ * |z.im| := mul_pos hc₁ him_pos
      have hd_le : ‖deriv F (ρ z)‖ ≤ M_F / (c₁ * |z.im|) :=
        hd_le_E.trans (div_le_div_of_nonneg_left hMF_nn hc1im_pos hinf_lb)
      rw [norm_mul, norm_mul]
      calc ‖μ z‖ * (‖deriv F (ρ z)‖ * ‖planarWirtingerDeriv ρ z‖) / ‖z - z₀‖
          ≤ ‖μ z‖ * ((M_F / (c₁ * |z.im|)) * ‖planarWirtingerDeriv ρ z‖) /
              ‖z - z₀‖ := by gcongr
        _ = (M_F / c₁) *
              (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) := by ring
    have hint_le :
        ∫ z : ℂ, ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖ ≤
          (M_F / c₁) * B₀ := by
      calc ∫ z : ℂ, ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖
          ≤ ∫ z : ℂ,
              (M_F / c₁) *
                (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) :=
            integral_mono_ae hint_norm (hwt_int.const_mul (M_F / c₁)) hpt_ae
        _ = (M_F / c₁) *
              ∫ z : ℂ,
                ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|) :=
            integral_const_mul _ _
        _ ≤ (M_F / c₁) * B₀ := mul_le_mul_of_nonneg_left hwt_le (by positivity)
    have hdiff_le :
        ‖(F ∘ ρ) z₀ - g_tilde z₀‖ ≤ Real.pi⁻¹ * c₁⁻¹ * B₀ * M_F := by
      rw [heq_z₀]
      calc ‖planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀‖
          ≤ Real.pi⁻¹ *
              ∫ z : ℂ, ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖ :=
            norm_planarCauchyPompeiu_le _ z₀
        _ ≤ Real.pi⁻¹ * ((M_F / c₁) * B₀) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
        _ = Real.pi⁻¹ * c₁⁻¹ * B₀ * M_F := by ring
    have hFz₀_le : ‖(F ∘ ρ) z₀‖ ≤ M_F := hF_bdd (ρ z₀) hz₀
    calc ‖g_tilde z₀‖
        = ‖(F ∘ ρ) z₀ - ((F ∘ ρ) z₀ - g_tilde z₀)‖ := by ring_nf
      _ ≤ ‖(F ∘ ρ) z₀‖ + ‖(F ∘ ρ) z₀ - g_tilde z₀‖ := norm_sub_le _ _
      _ ≤ M_F + Real.pi⁻¹ * c₁⁻¹ * B₀ * M_F := add_le_add hFz₀_le hdiff_le
      _ = C_S * M_F := by dsimp only [C_S]; ring
  have hg_hol : IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde :=
    ⟨hg_diff, C_S * M_F, mul_nonneg (zero_le_one.trans hCS_ge1) hMF_nn, hg_bound⟩
  have hg_sup : BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤ C_S * M_F :=
    BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le
      (mul_nonneg (zero_le_one.trans hCS_ge1) hMF_nn) hg_bound
  exact ⟨φ_F, g_tilde, hdec_F, hg_hol, hdec_g, hg_sup, hres⟩

end SemmesCauchyRepresentationProof

end Complex

end
