module

public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.CollisionOperator
public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.MaxwellianMoments
public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.HardSphereIntegral

/-!
# Multi-Species Boltzmann Momentum Exchange Rates

Angular averaging of post-collisional momentum shifts, radial-kernel momentum transfer reduction,
exact pseudo-Maxwellian momentum exchange rates in arbitrary dimension, equal-temperature
two-Maxwellian center-of-mass Gaussian reduction, and exact three-dimensional hard-sphere
momentum exchange rates with small-velocity asymptotics. All results are proved under standard
Lean axioms.

## Main declarations

- Angular averaging & radial reduction:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_sphereSurfaceMeasure_multiSigmaPostVel_sub`,
  `integrable_multiBoltzmannLossSmulIntegrand_id_of_prod`,
  `integrable_multiBoltzmannGainSmulIntegrand_id_of_radial`,
  `momentum_integral_multiBoltzmannCollisionOp_const_sigma`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.momentum_integral_multiBoltzmannCollisionOp_radial`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.momentum_integral_multiBoltzmannCollisionOp_vhs`.
- Pseudo-Maxwellian exchange:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.pseudoMaxwellianExchangeCoeff`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.pseudoMaxwellianExchangeCoeff_pos`,
  `momentum_integral_multiBoltzmannCollisionOp_vhs_zero`,
  `momentum_integral_multiBoltzmannCollisionOp_vhs_zero_of_moments`,
  `momentum_integral_multiBoltzmannCollisionOp_vhs_zero_multiMaxwellian`.
- Two-Maxwellian reduction & 3D hard-sphere exchange:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collFactorMu_symm`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collFactorGamma_symm`,
  `pi_rpow_mul_collFactorMu_rpow_mul_collMaxwellianProdConst`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_prod_multiMaxwellian_smul_sub`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_prod_multiMaxwellian_smul_sub_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereDragFactor_neg`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereExchangeCoeff`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereExchangeCoeff_symm`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereExchangeCoeff_pos`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereExchangeCoeff_zero`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.tendsto_hardSphereExchangeCoeff_nhds_zero`,
  `integrable_multiBoltzmannLossSmulIntegrand_vhs_one_multiMaxwellian`,
  `integrable_multiBoltzmannGainSmulIntegrand_vhs_one_multiMaxwellian`,
  `momentum_integral_multiBoltzmannCollisionOp_hardSphere_three`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

private abbrev VelSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev VelPair (d : ℕ) := VelSpace d × VelSpace d

private abbrev CollTriple (d : ℕ) := VelPair d × VelSpace d

/-! ### Section 1: Angular Averaging of Post-Collisional Momentum Shift -/

section AngularAveraging
private lemma integrable_id_sphereSurfaceMeasure (d : ℕ) :
    Integrable (fun σ : VelSpace d ↦ σ) (sphereSurfaceMeasure d) :=
  Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable
    (by filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with _ hσ; exact hσ.le)

/-- Spherical angular integral of the post-collisional velocity shift $v'_\sigma - v$ over
`sphereSurfaceMeasure d` for $m_1 + m_2 \neq 0$. -/
theorem integral_sphereSurfaceMeasure_multiSigmaPostVel_sub {d : ℕ} {m₁ m₂ : ℝ}
    (hm : m₁ + m₂ ≠ 0) (v vStar : EuclideanSpace ℝ (Fin d)) :
    (∫ σ, (multiSigmaPostVel m₁ m₂ v vStar σ - v) ∂sphereSurfaceMeasure d) =
      -(KineticTransport.sphereArea d * (m₂ / (m₁ + m₂))) • (v - vStar) := by
  have hpt (σ : VelSpace d) : multiSigmaPostVel m₁ m₂ v vStar σ - v =
      -((m₂ / (m₁ + m₂)) • (v - vStar)) + ((m₂ / (m₁ + m₂)) * ‖v - vStar‖) • σ := by
    rw [multiSigmaPostVel_apply, add_sub_right_comm, ← neg_sub v, sub_collCenterOfMass m₁ m₂ hm]
  have hlin : Integrable (fun σ : VelSpace d ↦ ((m₂ / (m₁ + m₂)) * ‖v - vStar‖) • σ)
      (sphereSurfaceMeasure d) :=
    (integrable_id_sphereSurfaceMeasure d).smul ((m₂ / (m₁ + m₂)) * ‖v - vStar‖)
  simp_rw [hpt]
  rw [integral_add (integrable_const _) hlin,
    integral_const, integral_smul, integral_sphereSurfaceMeasure_id, smul_zero, add_zero,
    sphereSurfaceMeasure_real_univ, smul_neg, smul_smul, ← neg_smul]

private lemma integrable_prod_smul {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → ℝ} {ψ : β → E} (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    Integrable (fun q : α × β ↦ φ q.1 • ψ q.2) (μ.prod ν) := by
  refine ⟨(hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).smul
    (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd), ?_⟩
  change (∫⁻ q : α × β, ‖φ q.1 • ψ q.2‖ₑ ∂(μ.prod ν)) < ⊤
  simp_rw [eNorm_smul]; rw [lintegral_prod (fun q : α × β ↦ ‖φ q.1‖ₑ * ‖ψ q.2‖ₑ)
    ((hφ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hψ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))]
  simp_rw [lintegral_const_mul'' _ hψ.aestronglyMeasurable.eNorm]
  rw [lintegral_mul_const'' _ hφ.aestronglyMeasurable.eNorm]; exact ENNReal.mul_lt_top hφ.2 hψ.2

private lemma integrable_prod_smul_swap {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : β → ℝ} {ψ : α → E} (hφ : Integrable φ ν) (hψ : Integrable ψ μ) :
    Integrable (fun q : α × β ↦ φ q.2 • ψ q.1) (μ.prod ν) :=
  ((⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ)).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (integrable_prod_smul hφ hψ)

private lemma integrable_fst_on_sphereSurfaceMeasure {d : ℕ} {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : α → E} (hF : Integrable F μ) :
    Integrable (fun q : α × VelSpace d ↦ F q.1) (μ.prod (sphereSurfaceMeasure d)) := by
  simpa only [one_smul] using integrable_prod_smul_swap (integrable_const (1 : ℝ)) hF

/-- Integrability of the momentum loss integrand for $B(z, \sigma) = b(z)$ from product-space
integrability on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem integrable_multiBoltzmannLossSmulIntegrand_id_of_prod {d : ℕ}
    {b f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (b (p.1 - p.2) * f p.1 * g p.2) • p.1) (volume.prod volume)) :
    Integrable (multiBoltzmannLossSmulIntegrand (fun z _ ↦ b z) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  rw [multiBoltzmannLossSmulIntegrand_def]; exact integrable_fst_on_sphereSurfaceMeasure h₁

private lemma norm_multiSigmaPostVel_le {d : ℕ} (m₁ m₂ : ℝ) (v vStar : VelSpace d)
    {σ : VelSpace d} (hσ : ‖σ‖ = 1) :
    ‖multiSigmaPostVel m₁ m₂ v vStar σ‖ ≤
      (|m₁ / (m₁ + m₂)| + |m₂ / (m₁ + m₂)|) * ‖v‖ + 2 * |m₂ / (m₁ + m₂)| * ‖vStar‖ := by
  rw [multiSigmaPostVel_apply, collCenterOfMass_def]
  have h1 : ‖(m₁ / (m₁ + m₂)) • v + (m₂ / (m₁ + m₂)) • vStar‖ ≤
      |m₁ / (m₁ + m₂)| * ‖v‖ + |m₂ / (m₁ + m₂)| * ‖vStar‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  have h2 : ‖((m₂ / (m₁ + m₂)) * ‖v - vStar‖) • σ‖ ≤ |m₂ / (m₁ + m₂)| * (‖v‖ + ‖vStar‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), hσ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_sub_le v vStar) (abs_nonneg _)
  linarith [(norm_add_le ((m₁ / (m₁ + m₂)) • v + (m₂ / (m₁ + m₂)) • vStar)
    (((m₂ / (m₁ + m₂)) * ‖v - vStar‖) • σ)).trans (add_le_add h1 h2)]

private lemma ae_gain_comp_multiSigmaTransform {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℝ}
    (hm : m₁ + m₂ ≠ 0) {b : VelSpace d → ℝ}
    (hb : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      b ((multiSigmaTransform m₁ m₂ q).1.1 - (multiSigmaTransform m₁ m₂ q).1.2) =
        b (q.1.1 - q.1.2)) (f g : VelSpace d → ℝ) :
    (fun q ↦ multiBoltzmannGainSmulIntegrand m₁ m₂ (fun z _ ↦ b z) f g id
        (multiSigmaTransform m₁ m₂ q)) =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q : CollTriple d ↦ (b (q.1.1 - q.1.2) * f q.1.1 * g q.1.2) •
        multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2 := by
  filter_upwards [ae_multiSigmaTransform_involutive hd m₁ m₂ hm, hb] with q hinv hbq
  rw [multiBoltzmannGainSmulIntegrand_apply, id_eq, hbq,
    show multiSigmaPostVel m₁ m₂ (multiSigmaTransform m₁ m₂ q).1.1
        (multiSigmaTransform m₁ m₂ q).1.2 (multiSigmaTransform m₁ m₂ q).2 = q.1.1 from by
      simpa [multiSigmaTransform_apply] using congrArg (·.1.1) hinv,
    show multiSigmaPostVelStar m₁ m₂ (multiSigmaTransform m₁ m₂ q).1.1
        (multiSigmaTransform m₁ m₂ q).1.2 (multiSigmaTransform m₁ m₂ q).2 = q.1.2 from by
      simpa [multiSigmaTransform_apply] using congrArg (·.1.2) hinv,
    multiSigmaTransform_apply]

private lemma ae_radial_multiSigmaTransform {d : ℕ} {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    {b : VelSpace d → ℝ} (hb : ∀ z w : VelSpace d, ‖z‖ = ‖w‖ → b z = b w) :
    ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      b ((multiSigmaTransform m₁ m₂ q).1.1 - (multiSigmaTransform m₁ m₂ q).1.2) =
        b (q.1.1 - q.1.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hσ
  rw [multiSigmaTransform_apply]; exact hb _ _ (norm_multiSigmaPostVel_sub_eq m₁ m₂ hm _ _ hσ)

/-- Integrability of the momentum gain integrand for a radial kernel $B(z, \sigma) = b(z)$ via
measure-preserving pushforward along `multiSigmaTransform`. -/
theorem integrable_multiBoltzmannGainSmulIntegrand_id_of_radial {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb_meas : Measurable b)
    (hb_rad : ∀ z w : EuclideanSpace ℝ (Fin d), ‖z‖ = ‖w‖ → b z = b w)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEMeasurable f volume) (hg_meas : AEMeasurable g volume)
    (h₁ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (b (p.1 - p.2) * f p.1 * g p.2) • p.1) (volume.prod volume))
    (h₂ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (b (p.1 - p.2) * f p.1 * g p.2) • p.2) (volume.prod volume)) :
    Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ (fun z _ ↦ b z) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let μ : Measure (CollTriple d) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let f₀ := hf_meas.mk f; let g₀ := hg_meas.mk g
  have hfg_ae : ∀ᵐ q ∂μ, f q.1.1 = f₀ q.1.1 ∧ g q.1.2 = g₀ q.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae ((Measure.quasiMeasurePreserving_fst.ae
      hf_meas.ae_eq_mk).and (Measure.quasiMeasurePreserving_snd.ae hg_meas.ae_eq_mk))
  have hmp := measurePreserving_multiSigmaTransform (d := d) hd m₁ m₂ hm
  let G₀ := multiBoltzmannGainSmulIntegrand m₁ m₂ (fun z _ ↦ b z) f₀ g₀ id
  have hpost₁ : Measurable (fun q : CollTriple d ↦ multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) := by
    simpa only [Function.comp_def, multiSigmaTransform_apply] using
      measurable_fst.fst.comp (measurable_multiSigmaTransform (d := d) m₁ m₂)
  have hpost₂ :
      Measurable (fun q : CollTriple d ↦ multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) := by
    simpa only [Function.comp_def, multiSigmaTransform_apply] using
      measurable_fst.snd.comp (measurable_multiSigmaTransform (d := d) m₁ m₂)
  have hG₀_meas : Measurable G₀ := by
    dsimp only [G₀]; rw [multiBoltzmannGainSmulIntegrand_def]
    exact (((hb_meas.comp (measurable_fst.fst.sub measurable_fst.snd)).mul
      (hf_meas.measurable_mk.comp hpost₁)).mul
      (hg_meas.measurable_mk.comp hpost₂)).smul measurable_fst.fst
  let G'₀ : CollTriple d → VelSpace d := fun q ↦
    (b (q.1.1 - q.1.2) * f₀ q.1.1 * g₀ q.1.2) • multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2
  have hG'₀_meas : Measurable G'₀ :=
    (((hb_meas.comp (measurable_fst.fst.sub measurable_fst.snd)).mul
      (hf_meas.measurable_mk.comp measurable_fst.fst)).mul
      (hg_meas.measurable_mk.comp measurable_fst.snd)).smul hpost₁
  have hdom := ((integrable_fst_on_sphereSurfaceMeasure (d := d) h₁).norm.const_mul
      (|m₁ / (m₁ + m₂)| + |m₂ / (m₁ + m₂)|)).add
    ((integrable_fst_on_sphereSurfaceMeasure (d := d) h₂).norm.const_mul (2 * |m₂ / (m₁ + m₂)|))
  have hG'₀_int : Integrable G'₀ μ := by
    refine Integrable.mono' hdom hG'₀_meas.aestronglyMeasurable ?_
    filter_upwards [hfg_ae, Measure.quasiMeasurePreserving_snd.ae
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q ⟨hfq, hgq⟩ hσ
    dsimp only [G'₀, Pi.add_apply]; rw [← hfq, ← hgq, norm_smul, norm_smul, norm_smul]
    linarith [mul_le_mul_of_nonneg_left (norm_multiSigmaPostVel_le m₁ m₂ q.1.1 q.1.2 hσ)
      (norm_nonneg (b (q.1.1 - q.1.2) * f q.1.1 * g q.1.2))]
  refine ((hmp.integrable_comp hG₀_meas.aestronglyMeasurable).mp (hG'₀_int.congr
    (ae_gain_comp_multiSigmaTransform hd hm (ae_radial_multiSigmaTransform hm hb_rad)
      f₀ g₀).symm)).congr ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae hfg_ae] with q hq
  rw [multiSigmaTransform_apply] at hq
  simp only [G₀, multiBoltzmannGainSmulIntegrand_apply, id_eq, hq.1, hq.2]

/-- Momentum-exchange integral identity for a $\sigma$-independent kernel $B(z, \sigma) = b(z)$
that is almost-everywhere invariant under `multiSigmaTransform`. -/
theorem momentum_integral_multiBoltzmannCollisionOp_const_sigma {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      b ((multiSigmaTransform m₁ m₂ q).1.1 - (multiSigmaTransform m₁ m₂ q).1.2) =
        b (q.1.1 - q.1.2)) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hGain : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ (fun z _ ↦ b z) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossSmulIntegrand (fun z _ ↦ b z) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (fun z _ ↦ b z) f g v) • v) =
      -(KineticTransport.sphereArea d * collReducedMass m₁ m₂) •
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (b (p.1 - p.2) * f p.1 * g p.2) • (p.1 - p.2) := by
  let μ : Measure (CollTriple d) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hG'_int : Integrable (fun q : CollTriple d ↦
      (b (q.1.1 - q.1.2) * f q.1.1 * g q.1.2) • multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) μ :=
    (((measurePreserving_multiSigmaTransform hd m₁ m₂ hm).integrable_comp
      hGain.aestronglyMeasurable).mpr hGain).congr (ae_gain_comp_multiSigmaTransform hd hm hb f g)
  have hDiff_int : Integrable (fun q : CollTriple d ↦ (b (q.1.1 - q.1.2) * f q.1.1 * g q.1.2) •
      (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2 - q.1.1)) μ :=
    (hG'_int.sub hLoss).congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [Pi.sub_apply, multiBoltzmannLossSmulIntegrand_apply, id_eq, ← smul_sub])
  have hweak : (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (fun z _ ↦ b z) f g v) • v) =
      ∫ q, (b (q.1.1 - q.1.2) * f q.1.1 * g q.1.2) •
        (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2 - q.1.1) ∂μ :=
    integral_multiBoltzmannCollisionOp_smul_eq (ψ := id) hd hm hb hGain hLoss
  rw [hweak, integral_prod _ hDiff_int]
  simp_rw [show ∀ p : VelPair d, (∫ σ, (b (p.1 - p.2) * f p.1 * g p.2) •
      (multiSigmaPostVel m₁ m₂ p.1 p.2 σ - p.1) ∂sphereSurfaceMeasure d) =
    (-(KineticTransport.sphereArea d * (m₂ / (m₁ + m₂)))) •
      ((b (p.1 - p.2) * f p.1 * g p.2) • (p.1 - p.2)) from fun _ ↦ by
    rw [integral_smul, integral_sphereSurfaceMeasure_multiSigmaPostVel_sub hm,
      smul_smul, smul_smul, mul_comm]]
  rw [Measure.volume_eq_prod, integral_smul, smul_smul, collReducedMass_def]
  congr 1; ring

/-- Momentum-exchange integral identity for any radial $\sigma$-independent collision kernel
$B(z, \sigma) = b(z)$ satisfying $b(z) = b(w)$ whenever $\lVert z \rVert = \lVert w \rVert$. -/
theorem momentum_integral_multiBoltzmannCollisionOp_radial {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ∀ z w : EuclideanSpace ℝ (Fin d), ‖z‖ = ‖w‖ → b z = b w)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hGain : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ (fun z _ ↦ b z) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossSmulIntegrand (fun z _ ↦ b z) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (fun z _ ↦ b z) f g v) • v) =
      -(KineticTransport.sphereArea d * collReducedMass m₁ m₂) •
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (b (p.1 - p.2) * f p.1 * g p.2) • (p.1 - p.2) :=
  momentum_integral_multiBoltzmannCollisionOp_const_sigma hd hm
    (ae_radial_multiSigmaTransform hm hb) hGain hLoss

/-- Momentum-exchange integral identity for a general VHS kernel
$B(z, \sigma) = C \lVert z \rVert^\gamma$. -/
theorem momentum_integral_multiBoltzmannCollisionOp_vhs {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) (C γ : ℝ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hGain : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ (vhsCollisionKernel C γ) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossSmulIntegrand (vhsCollisionKernel C γ) f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (vhsCollisionKernel C γ) f g v) • v) =
      -(KineticTransport.sphereArea d * collReducedMass m₁ m₂) •
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (C * ‖p.1 - p.2‖ ^ γ * f p.1 * g p.2) • (p.1 - p.2) := by
  rw [vhsCollisionKernel_def] at hGain hLoss ⊢
  exact momentum_integral_multiBoltzmannCollisionOp_radial hd hm (fun _ _ h ↦ by rw [h])
    hGain hLoss

end AngularAveraging

/-! ### Section 2: Exact Pseudo-Maxwellian Momentum Exchange Rate (`γ = 0`) -/

section PseudoMaxwellianExchange

/-- Pseudo-Maxwellian momentum exchange coefficient
$K_{\mathrm{PM}}(d, C, m_1, m_2) = \frac{C \, |\mathbb{S}^{d-1}|}{m_1 + m_2}$. -/
noncomputable def pseudoMaxwellianExchangeCoeff (d : ℕ) (C m₁ m₂ : ℝ) : ℝ :=
  C * KineticTransport.sphereArea d / (m₁ + m₂)

/-- Unfolding identity for `pseudoMaxwellianExchangeCoeff`. -/
theorem pseudoMaxwellianExchangeCoeff_def :
    pseudoMaxwellianExchangeCoeff = fun d C m₁ m₂ ↦
      C * KineticTransport.sphereArea d / (m₁ + m₂) := by rfl

/-- Pointwise evaluation formula for `pseudoMaxwellianExchangeCoeff`. -/
@[simp, grind =] lemma pseudoMaxwellianExchangeCoeff_apply (d : ℕ) (C m₁ m₂ : ℝ) :
    pseudoMaxwellianExchangeCoeff d C m₁ m₂ =
      C * KineticTransport.sphereArea d / (m₁ + m₂) := by rfl

/-- Symmetry of `pseudoMaxwellianExchangeCoeff` under $(m_1, m_2) \mapsto (m_2, m_1)$. -/
lemma pseudoMaxwellianExchangeCoeff_symm (d : ℕ) (C m₁ m₂ : ℝ) :
    pseudoMaxwellianExchangeCoeff d C m₁ m₂ = pseudoMaxwellianExchangeCoeff d C m₂ m₁ := by
  simp only [pseudoMaxwellianExchangeCoeff_apply, add_comm m₁ m₂]

/-- Strict positivity of `pseudoMaxwellianExchangeCoeff` for $1 \le d$ and $C, m_1, m_2 > 0$. -/
theorem pseudoMaxwellianExchangeCoeff_pos {d : ℕ} (hd : 1 ≤ d) {C m₁ m₂ : ℝ}
    (hC : 0 < C) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < pseudoMaxwellianExchangeCoeff d C m₁ m₂ := by
  rw [pseudoMaxwellianExchangeCoeff_apply]
  have hS := KineticTransport.sphereArea_pos hd; positivity

/-- Nonnegativity of `pseudoMaxwellianExchangeCoeff` for $1 \le d$, $C \ge 0$, $m_1, m_2 > 0$. -/
lemma pseudoMaxwellianExchangeCoeff_nonneg {d : ℕ} (hd : 1 ≤ d) {C m₁ m₂ : ℝ}
    (hC : 0 ≤ C) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 ≤ pseudoMaxwellianExchangeCoeff d C m₁ m₂ := by
  rw [pseudoMaxwellianExchangeCoeff_apply]
  have hS := (KineticTransport.sphereArea_pos hd).le; positivity

/-- Exact closed-form momentum exchange rate for pseudo-Maxwellian molecules
($B = C = \mathrm{vhsCollisionKernel}\, C\, 0$) in arbitrary dimension $d \ge 1$ for any
$L^1$ velocity distributions $f, g$ with finite first moments. -/
theorem momentum_integral_multiBoltzmannCollisionOp_vhs_zero {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ C : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC : 0 ≤ C)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hfv : Integrable (fun v ↦ f v • v) volume) (hgv : Integrable (fun v ↦ g v • v) volume) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (vhsCollisionKernel C 0) f g v) • v) =
      -(pseudoMaxwellianExchangeCoeff d C m₁ m₂) •
        ((m₂ * ∫ v, g v) • (m₁ • ∫ v, f v • v) - (m₁ * ∫ v, f v) • (m₂ • ∫ v, g v • v)) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hB_trans :=
    IsBoltzmannCollisionKernel.ae_multiSigmaTransform
      hd (isBoltzmannCollisionKernel_vhsCollisionKernel_zero hC d) hm
  have h₁ : Integrable (fun p : VelPair d ↦ (C * f p.1 * g p.2) • p.1) (volume.prod volume) :=
    ((integrable_prod_smul_swap hg hfv).smul C).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, smul_smul]; congr 1; ring)
  have h₂ : Integrable (fun p : VelPair d ↦ (C * f p.1 * g p.2) • p.2) (volume.prod volume) :=
    ((integrable_prod_smul hf hgv).smul C).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, smul_smul]; congr 1; ring)
  have hGain₀ := integrable_multiBoltzmannGainSmulIntegrand_id_of_radial hd hm
    (b := fun _ ↦ C) measurable_const (fun _ _ _ ↦ rfl)
    hf.aestronglyMeasurable.aemeasurable hg.aestronglyMeasurable.aemeasurable h₁ h₂
  have hLoss₀ := integrable_multiBoltzmannLossSmulIntegrand_id_of_prod (b := fun _ ↦ C) h₁
  rw [show vhsCollisionKernel (d := d) C 0 = fun _ _ ↦ C from
    funext₂ fun z σ ↦ vhsCollisionKernel_zero C z σ] at hB_trans ⊢
  rw [momentum_integral_multiBoltzmannCollisionOp_const_sigma hd hm hB_trans hGain₀ hLoss₀]
  have hsplit : (∫ p : VelPair d, (C * f p.1 * g p.2) • (p.1 - p.2)) =
      C • ((∫ v, g v) • (∫ v, f v • v) - (∫ v, f v) • (∫ v, g v • v)) := by
    simp_rw [smul_sub (C * f _ * g _)]; rw [Measure.volume_eq_prod, integral_sub h₁ h₂]
    have hp₁ : (∫ p : VelPair d, (C * f p.1 * g p.2) • p.1 ∂volume.prod volume) =
        C • ((∫ v, g v) • (∫ v, f v • v)) := by
      rw [integral_prod _ h₁]
      simp_rw [show ∀ v : VelSpace d, (∫ vStar, (C * f v * g vStar) • v) =
          (C * ∫ vStar, g vStar) • (f v • v) from fun v ↦ by
        simp_rw [show ∀ vStar, (C * f v * g vStar) • v = g vStar • ((C * f v) • v) from
          fun _ ↦ by rw [smul_smul]; congr 1; ring, integral_smul_const, smul_smul]
        congr 1; ring, integral_smul, smul_smul]
    have hp₂ : (∫ p : VelPair d, (C * f p.1 * g p.2) • p.2 ∂volume.prod volume) =
        C • ((∫ v, f v) • (∫ v, g v • v)) := by
      rw [integral_prod _ h₂]
      simp_rw [show ∀ v : VelSpace d, (∫ vStar, (C * f v * g vStar) • vStar) =
          (C * f v) • (∫ vStar, g vStar • vStar) from fun v ↦ by
        simp_rw [show ∀ vStar, (C * f v * g vStar) • vStar = (C * f v) • (g vStar • vStar) from
          fun _ ↦ by rw [smul_smul, mul_assoc], integral_smul],
        integral_smul_const, smul_smul, integral_const_mul C f]
    rw [hp₁, hp₂, ← smul_sub]
  rw [hsplit, pseudoMaxwellianExchangeCoeff_apply, collReducedMass_def]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hm]

/-- Macroscopic bulk-velocity form of the pseudo-Maxwellian momentum exchange rate when
$\int f = n_1$, $\int g = n_2$, $\int f(v) v = n_1 u_1$, and $\int g(v) v = n_2 u_2$. -/
theorem momentum_integral_multiBoltzmannCollisionOp_vhs_zero_of_moments {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ C : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC : 0 ≤ C)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {n₁ n₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hfv : Integrable (fun v ↦ f v • v) volume) (hgv : Integrable (fun v ↦ g v • v) volume)
    (h_mass₁ : (∫ v, f v) = n₁) (h_mass₂ : (∫ v, g v) = n₂)
    (h_mom₁ : (∫ v, f v • v) = n₁ • u₁) (h_mom₂ : (∫ v, g v • v) = n₂ • u₂) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (vhsCollisionKernel C 0) f g v) • v) =
      -(pseudoMaxwellianExchangeCoeff d C m₁ m₂ * (m₁ * n₁) * (m₂ * n₂)) • (u₁ - u₂) := by
  rw [momentum_integral_multiBoltzmannCollisionOp_vhs_zero hd hm₁ hm₂ hC hf hg hfv hgv,
    h_mass₁, h_mass₂, h_mom₁, h_mom₂]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Specialization of the pseudo-Maxwellian momentum exchange rate to two local Maxwellians
at arbitrary temperatures $T_1, T_2 > 0$. -/
theorem momentum_integral_multiBoltzmannCollisionOp_vhs_zero_multiMaxwellian {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ T₁ T₂ C : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hC : 0 ≤ C)
    (n₁ n₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (vhsCollisionKernel C 0)
        (multiMaxwellian m₁ n₁ u₁ T₁) (multiMaxwellian m₂ n₂ u₂ T₂) v) • v) =
      -(pseudoMaxwellianExchangeCoeff d C m₁ m₂ * (m₁ * n₁) * (m₂ * n₂)) • (u₁ - u₂) :=
  momentum_integral_multiBoltzmannCollisionOp_vhs_zero_of_moments hd hm₁ hm₂ hC
    (integrable_multiMaxwellian hm₁ n₁ u₁ hT₁) (integrable_multiMaxwellian hm₂ n₂ u₂ hT₂)
    (integrable_smul_id_multiMaxwellian hm₁ n₁ u₁ hT₁)
    (integrable_smul_id_multiMaxwellian hm₂ n₂ u₂ hT₂)
    (integral_multiMaxwellian hm₁ n₁ u₁ hT₁) (integral_multiMaxwellian hm₂ n₂ u₂ hT₂)
    (integral_multiMaxwellian_smul_id hm₁ n₁ u₁ hT₁)
    (integral_multiMaxwellian_smul_id hm₂ n₂ u₂ hT₂)

end PseudoMaxwellianExchange

/-! ### Section 3: Equal-Temperature Two-Maxwellian Center-of-Mass Integral Reduction -/

section TwoMaxwellianReduction

/-- Species-swap symmetry of `collFactorMu`. -/
lemma collFactorMu_symm (m₁ m₂ T : ℝ) : collFactorMu m₁ m₂ T = collFactorMu m₂ m₁ T := by
  simp only [collFactorMu_apply, add_comm m₁ m₂]

/-- Species-swap symmetry of `collFactorGamma`. -/
lemma collFactorGamma_symm (m₁ m₂ T : ℝ) : collFactorGamma m₁ m₂ T = collFactorGamma m₂ m₁ T := by
  simp only [collFactorGamma_apply, add_comm m₁ m₂, mul_comm m₁ m₂]

/-- Normalization identity integrating out the center-of-mass Gaussian factor:
$\pi^{d / 2} \mu_{\mathrm{cm}}^{d / 2} C_d(m_1, m_2, n_1, n_2, T) =
n_1 n_2 / (\pi \gamma)^{d / 2}$ for $m_1, m_2, T > 0$. -/
theorem pi_rpow_mul_collFactorMu_rpow_mul_collMaxwellianProdConst {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (n₁ n₂ : ℝ) :
    Real.pi ^ ((d : ℝ) / 2) * (collFactorMu m₁ m₂ T) ^ ((d : ℝ) / 2) *
        collMaxwellianProdConst d m₁ m₂ n₁ n₂ T =
      n₁ * n₂ / (Real.pi * collFactorGamma m₁ m₂ T) ^ ((d : ℝ) / 2) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hμ : 0 < collFactorMu m₁ m₂ T := collFactorMu_pos hm₁ hm₂ hT
  have hγ : 0 < collFactorGamma m₁ m₂ T := collFactorGamma_pos hm₁ hm₂ hT
  have h2πT : 0 < 2 * Real.pi * T := by positivity
  have hprod_base : (Real.pi * collFactorMu m₁ m₂ T) * (Real.pi * collFactorGamma m₁ m₂ T) =
      (2 * Real.pi * T) ^ 2 / (m₁ * m₂) := by
    rw [collFactorMu_apply, collFactorGamma_apply]; field_simp [hm, hm₁.ne', hm₂.ne']
  have hprod_rpow : (Real.pi * collFactorMu m₁ m₂ T) ^ ((d : ℝ) / 2) *
        (Real.pi * collFactorGamma m₁ m₂ T) ^ ((d : ℝ) / 2) =
      (2 * Real.pi * T) ^ d / (m₁ * m₂) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), hprod_base,
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 * Real.pi * T) 2, ← Real.rpow_mul h2πT.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hγ_ne : (Real.pi * collFactorGamma m₁ m₂ T) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have h2πT_ne : (2 * Real.pi * T) ^ d ≠ 0 := by positivity
  have hm_rpow_ne : (m₁ * m₂) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  rw [← Real.mul_rpow Real.pi_pos.le hμ.le, collMaxwellianProdConst_apply, eq_div_iff hγ_ne]
  have hrew : (Real.pi * collFactorMu m₁ m₂ T) ^ ((d : ℝ) / 2) *
        (n₁ * n₂ * (m₁ * m₂) ^ ((d : ℝ) / 2) / (2 * Real.pi * T) ^ d) *
        (Real.pi * collFactorGamma m₁ m₂ T) ^ ((d : ℝ) / 2) =
      n₁ * n₂ * (m₁ * m₂) ^ ((d : ℝ) / 2) / (2 * Real.pi * T) ^ d *
        ((2 * Real.pi * T) ^ d / (m₁ * m₂) ^ ((d : ℝ) / 2)) := by rw [← hprod_rpow]; ring
  rw [hrew]; field_simp [h2πT_ne, hm_rpow_ne]

private noncomputable def centerDiffLinearEquiv {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    VelPair d ≃ₗ[ℝ] VelPair d where
  toFun p := (collCenterOfMass m₁ m₂ p.1 p.2, p.1 - p.2)
  invFun p := (p.1 + (m₂ / (m₁ + m₂)) • p.2, p.1 - (m₁ / (m₁ + m₂)) • p.2)
  map_add' _ _ := Prod.ext (by ext i; simp [collCenterOfMass_def]; ring)
    (by ext i; simp [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' _ _ := Prod.ext (by ext i; simp [collCenterOfMass_def]; ring)
    (by ext i; simp [Prod.smul_fst, Prod.smul_snd]; ring)
  left_inv _ := Prod.ext (by ext i; simp [collCenterOfMass_def]; field_simp [hm]; ring)
    (by ext i; simp [collCenterOfMass_def]; field_simp [hm]; ring)
  right_inv _ := Prod.ext (by ext i; simp [collCenterOfMass_def]; field_simp [hm]; ring)
    (by ext i; simp; field_simp [hm]; ring)

private lemma abs_det_centerDiffLinearEquiv {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    |LinearMap.det (centerDiffLinearEquiv (d := d) m₁ m₂ hm).toLinearMap| = 1 := by
  let L := centerDiffLinearEquiv (d := d) m₁ m₂ hm
  let S : VelPair d →ₗ[ℝ] VelPair d :=
    { toFun := fun p ↦ (p.1 + (m₂ / (m₁ + m₂)) • p.2, -p.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [smul_add]; abel) (by simp; abel)
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; simp; ring) (by simp) }
  let F : VelPair d →ₗ[ℝ] VelPair d :=
    { toFun := fun p ↦ (p.1, -p.2), map_add' := fun _ _ ↦ Prod.ext rfl (by simp; abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp) }
  let D : VelPair d →ₗ[ℝ] VelPair d :=
    { toFun := fun p ↦ (p.1, p.1 - p.2), map_add' := fun _ _ ↦ Prod.ext rfl (by simp; abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [smul_sub]) }
  have hcomp : L.toLinearMap = (S.comp F).comp D := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ (by ext i; simp [L, centerDiffLinearEquiv, S, F, D])
    ext i
    simp only [L, centerDiffLinearEquiv, S, F, D, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, collCenterOfMass_def, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hm]; ring
  have hdet_of_inv (M : VelPair d →ₗ[ℝ] VelPair d) (hM : M.comp M = LinearMap.id) :
      |LinearMap.det M| = 1 := by
    have hsq : LinearMap.det M * LinearMap.det M = 1 := by
      rw [← LinearMap.det_comp, hM, LinearMap.det_id]
    nlinarith [abs_nonneg (LinearMap.det M),
      show |LinearMap.det M| * |LinearMap.det M| = 1 by rw [← abs_mul, hsq, abs_one]]
  rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
    hdet_of_inv S (LinearMap.ext fun p ↦ Prod.ext (by ext i; simp [S]) (by ext i; simp [S])),
    hdet_of_inv F (LinearMap.ext fun _ ↦ Prod.ext rfl (by simp [F])),
    hdet_of_inv D (LinearMap.ext fun _ ↦ Prod.ext rfl (by simp [D])), one_mul, one_mul]

private lemma measurePreserving_centerDiff {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    MeasurePreserving
      ((centerDiffLinearEquiv (d := d) m₁ m₂ hm
        ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)
      (volume.prod volume) (volume.prod volume) := by
  let L := centerDiffLinearEquiv (d := d) m₁ m₂ hm
  let e := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have : (volume : Measure (VelPair d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [← Measure.volume_eq_prod]; refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs]; change volume (L ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearEquiv volume L]
  have hmul := congrArg (fun M ↦ |LinearMap.det M|)
    (LinearMap.ext L.left_inv : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id)
  rw [LinearMap.det_comp, LinearMap.det_id, abs_mul, abs_one,
    abs_det_centerDiffLinearEquiv m₁ m₂ hm, mul_one] at hmul
  rw [hmul, ENNReal.ofReal_one, one_mul]

private lemma exp_collCenterOfMass_eq_multiMaxwellian {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (ucm V : VelSpace d) :
    Real.exp (-‖ucm - V‖ ^ 2 / collFactorMu m₁ m₂ T) =
      multiMaxwellian (m₁ + m₂)
        ((Real.pi * collFactorMu m₁ m₂ T) ^ ((d : ℝ) / 2)) ucm T V := by
  have hm : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  have hμ : 0 < collFactorMu m₁ m₂ T := collFactorMu_pos hm₁ hm₂ hT
  rw [multiMaxwellian_apply, ← Real.mul_rpow (by positivity) (by positivity)]
  have hbase : (Real.pi * collFactorMu m₁ m₂ T) * ((m₁ + m₂) / (2 * Real.pi * T)) = 1 := by
    rw [collFactorMu_apply]; field_simp [hm.ne', Real.pi_pos.ne', hT.ne']
  rw [hbase, Real.one_rpow, one_mul, norm_sub_rev ucm V, collFactorMu_apply]
  congr 1; field_simp [hm.ne', hT.ne']

private lemma prod_multiMaxwellian_smul_sub_eq {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (n₁ n₂ : ℝ)
    (u₁ u₂ : VelSpace d) (b : VelSpace d → ℝ) (p : VelPair d) :
    (b (p.1 - p.2) * multiMaxwellian m₁ n₁ u₁ T p.1 *
        multiMaxwellian m₂ n₂ u₂ T p.2) • (p.1 - p.2) =
      collMaxwellianProdConst d m₁ m₂ n₁ n₂ T •
        (Real.exp (-‖collCenterOfMass m₁ m₂ u₁ u₂ - collCenterOfMass m₁ m₂ p.1 p.2‖ ^ 2 /
            collFactorMu m₁ m₂ T) •
          ((b (p.1 - p.2) * Real.exp (-‖(p.1 - p.2) - (u₁ - u₂)‖ ^ 2 /
              collFactorGamma m₁ m₂ T)) • (p.1 - p.2))) := by
  rw [mul_assoc (b (p.1 - p.2)),
    multiMaxwellian_mul_eq_exp_centerOfMass_sub hm₁ hm₂ n₁ n₂ u₁ u₂ hT p.1 p.2,
    collRelCenterOfMass_apply,
    show -‖collCenterOfMass m₁ m₂ u₁ u₂ - collCenterOfMass m₁ m₂ p.1 p.2‖ ^ 2 /
        collFactorMu m₁ m₂ T - ‖p.1 - p.2 - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T =
      (-‖collCenterOfMass m₁ m₂ u₁ u₂ - collCenterOfMass m₁ m₂ p.1 p.2‖ ^ 2 /
        collFactorMu m₁ m₂ T) + (-‖p.1 - p.2 - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)
      by ring,
    Real.exp_add, smul_smul, smul_smul]
  congr 1; ring

/-- Integrability on $\mathbb{R}^d \times \mathbb{R}^d$ of the two-Maxwellian relative-velocity
integrand $(v, v_*) \mapsto b(v - v_*) M_1(v) M_2(v_*) (v - v_*)$. -/
theorem integrable_prod_multiMaxwellian_smul_sub {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (n₁ n₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (b w * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w) volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (b (p.1 - p.2) * multiMaxwellian m₁ n₁ u₁ T p.1 *
        multiMaxwellian m₂ n₂ u₂ T p.2) • (p.1 - p.2)) (volume.prod volume) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  let ucm := collCenterOfMass m₁ m₂ u₁ u₂
  have hφ_int : Integrable (fun V ↦ Real.exp (-‖ucm - V‖ ^ 2 / collFactorMu m₁ m₂ T)) volume := by
    simp_rw [exp_collCenterOfMass_eq_multiMaxwellian hm₁ hm₂ hT ucm]
    exact integrable_multiMaxwellian (add_pos hm₁ hm₂) _ ucm hT
  exact (((measurePreserving_centerDiff (d := d) m₁ m₂ hm).integrable_comp_emb
    (centerDiffLinearEquiv m₁ m₂ hm
      ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
    ((integrable_prod_smul hφ_int hint).smul (collMaxwellianProdConst d m₁ m₂ n₁ n₂ T))).congr
    (Filter.Eventually.of_forall fun p ↦
      (prod_multiMaxwellian_smul_sub_eq hm₁ hm₂ hT n₁ n₂ u₁ u₂ b p).symm)

/-- Reduction of the two-Maxwellian relative-velocity integral on $\mathbb{R}^d \times
\mathbb{R}^d$ to a single Gaussian-weighted integral on $\mathbb{R}^d$ at equal temperature
$T > 0$. -/
theorem integral_prod_multiMaxwellian_smul_sub_eq {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (n₁ n₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (b w * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w) volume) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (b (p.1 - p.2) * multiMaxwellian m₁ n₁ u₁ T p.1 *
          multiMaxwellian m₂ n₂ u₂ T p.2) • (p.1 - p.2)) =
      (n₁ * n₂ / (Real.pi * collFactorGamma m₁ m₂ T) ^ ((d : ℝ) / 2)) •
        ∫ w : EuclideanSpace ℝ (Fin d),
          (b w * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hμ : 0 < collFactorMu m₁ m₂ T := collFactorMu_pos hm₁ hm₂ hT
  let ucm := collCenterOfMass m₁ m₂ u₁ u₂
  let e := (centerDiffLinearEquiv (d := d) m₁ m₂ hm
    ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let φ : VelSpace d → ℝ := fun V ↦ Real.exp (-‖ucm - V‖ ^ 2 / collFactorMu m₁ m₂ T)
  have hφ_int : Integrable φ volume := by
    simp_rw [φ, exp_collCenterOfMass_eq_multiMaxwellian hm₁ hm₂ hT ucm]
    exact integrable_multiMaxwellian (add_pos hm₁ hm₂) _ ucm hT
  have hφ_val : (∫ V, φ V) = (Real.pi * collFactorMu m₁ m₂ T) ^ ((d : ℝ) / 2) := by
    simp_rw [φ, exp_collCenterOfMass_eq_multiMaxwellian hm₁ hm₂ hT ucm]
    exact integral_multiMaxwellian (add_pos hm₁ hm₂) _ ucm hT
  let F : VelPair d → VelSpace d := fun q ↦ collMaxwellianProdConst d m₁ m₂ n₁ n₂ T •
    (φ q.1 • ((b q.2 * Real.exp (-‖q.2 - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • q.2))
  simp_rw [show ∀ p : VelPair d, (b (p.1 - p.2) * multiMaxwellian m₁ n₁ u₁ T p.1 *
      multiMaxwellian m₂ n₂ u₂ T p.2) • (p.1 - p.2) = F (e p) from
    fun p ↦ prod_multiMaxwellian_smul_sub_eq hm₁ hm₂ hT n₁ n₂ u₁ u₂ b p]
  rw [Measure.volume_eq_prod,
    (measurePreserving_centerDiff (d := d) m₁ m₂ hm).integral_comp e.measurableEmbedding F]
  dsimp only [F]
  rw [integral_smul, integral_prod _ (integrable_prod_smul hφ_int hint)]
  simp_rw [integral_smul, integral_smul_const, hφ_val, smul_smul,
    Real.mul_rpow Real.pi_pos.le hμ.le]
  congr 1
  rw [mul_comm, pi_rpow_mul_collFactorMu_rpow_mul_collMaxwellianProdConst hm₁ hm₂ hT n₁ n₂]

end TwoMaxwellianReduction

/-! ### Section 4: Exact 3D Hard-Sphere Momentum Exchange Rate (`d = 3`, `γ = 1`) -/

section HardSphereExchange

/-- Evenness of `hardSphereDragFactor` in the relative bulk velocity $\nu \mapsto -\nu$. -/
lemma hardSphereDragFactor_neg (γ : ℝ) (ν : EuclideanSpace ℝ (Fin 3)) :
    hardSphereDragFactor γ (-ν) = hardSphereDragFactor γ ν := by
  simp only [hardSphereDragFactor_apply, neg_eq_zero, norm_neg]

/-- Three-dimensional hard-sphere momentum exchange coefficient
$K_{\mathrm{HS}}(C, m_1, m_2, T, \nu) =
\frac{4 C}{\sqrt{\pi} (m_1 + m_2) \gamma^{3 / 2}} D(\gamma, \nu)$. -/
noncomputable def hardSphereExchangeCoeff (C m₁ m₂ T : ℝ) (ν : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * C / (Real.sqrt Real.pi * (m₁ + m₂) * (collFactorGamma m₁ m₂ T) ^ (3 / 2 : ℝ))) *
    hardSphereDragFactor (collFactorGamma m₁ m₂ T) ν

/-- Unfolding identity for `hardSphereExchangeCoeff`. -/
theorem hardSphereExchangeCoeff_def :
    hardSphereExchangeCoeff = fun C m₁ m₂ T ν ↦
      (4 * C / (Real.sqrt Real.pi * (m₁ + m₂) * (collFactorGamma m₁ m₂ T) ^ (3 / 2 : ℝ))) *
        hardSphereDragFactor (collFactorGamma m₁ m₂ T) ν := by rfl

/-- Pointwise evaluation formula for `hardSphereExchangeCoeff`. -/
@[simp, grind =] lemma hardSphereExchangeCoeff_apply (C m₁ m₂ T : ℝ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    hardSphereExchangeCoeff C m₁ m₂ T ν =
      (4 * C / (Real.sqrt Real.pi * (m₁ + m₂) * (collFactorGamma m₁ m₂ T) ^ (3 / 2 : ℝ))) *
        hardSphereDragFactor (collFactorGamma m₁ m₂ T) ν := by rfl

/-- Evenness of `hardSphereExchangeCoeff` under $\nu \mapsto -\nu$. -/
lemma hardSphereExchangeCoeff_neg (C m₁ m₂ T : ℝ) (ν : EuclideanSpace ℝ (Fin 3)) :
    hardSphereExchangeCoeff C m₁ m₂ T (-ν) = hardSphereExchangeCoeff C m₁ m₂ T ν := by
  simp only [hardSphereExchangeCoeff_apply, hardSphereDragFactor_neg]

/-- Species-swap symmetry of `hardSphereExchangeCoeff` for relative bulk velocities. -/
theorem hardSphereExchangeCoeff_symm (C m₁ m₂ T : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    hardSphereExchangeCoeff C m₁ m₂ T (u₁ - u₂) =
      hardSphereExchangeCoeff C m₂ m₁ T (u₂ - u₁) := by
  rw [show u₂ - u₁ = -(u₁ - u₂) by abel, hardSphereExchangeCoeff_neg]
  simp only [hardSphereExchangeCoeff_apply, collFactorGamma_symm m₂ m₁ T, add_comm m₂ m₁]

/-- Strict positivity of `hardSphereExchangeCoeff` for $C, m_1, m_2, T > 0$. -/
theorem hardSphereExchangeCoeff_pos {C m₁ m₂ T : ℝ} (hC : 0 < C) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hT : 0 < T) (ν : EuclideanSpace ℝ (Fin 3)) :
    0 < hardSphereExchangeCoeff C m₁ m₂ T ν := by
  rw [hardSphereExchangeCoeff_apply]
  have hD := hardSphereDragFactor_pos (collFactorGamma_pos hm₁ hm₂ hT) ν
  have hγ := collFactorGamma_pos hm₁ hm₂ hT; positivity

/-- Nonnegativity of `hardSphereExchangeCoeff` for $C \ge 0$ and $m_1, m_2, T > 0$. -/
lemma hardSphereExchangeCoeff_nonneg {C m₁ m₂ T : ℝ} (hC : 0 ≤ C) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hT : 0 < T) (ν : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ hardSphereExchangeCoeff C m₁ m₂ T ν := by
  rw [hardSphereExchangeCoeff_apply]
  have hD := (hardSphereDragFactor_pos (collFactorGamma_pos hm₁ hm₂ hT) ν).le
  have hγ := collFactorGamma_pos hm₁ hm₂ hT; positivity

/-- Zero-relative-velocity value of `hardSphereExchangeCoeff` for $m_1, m_2, T > 0$. -/
theorem hardSphereExchangeCoeff_zero (C : ℝ) {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) :
    hardSphereExchangeCoeff C m₁ m₂ T 0 =
      32 * C * Real.sqrt (Real.pi * collFactorGamma m₁ m₂ T) / (3 * (m₁ + m₂)) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hγ : 0 < collFactorGamma m₁ m₂ T := collFactorGamma_pos hm₁ hm₂ hT
  have hr3 : (collFactorGamma m₁ m₂ T) ^ (3 / 2 : ℝ) =
      collFactorGamma m₁ m₂ T * Real.sqrt (collFactorGamma m₁ m₂ T) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hγ,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hardSphereExchangeCoeff_apply, hardSphereDragFactor_zero, hr3, Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hγ).ne', hγ.ne', hm]
  rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hγ.le]; ring

/-- Small-relative-velocity limit of `hardSphereExchangeCoeff` as $\nu \to 0$. -/
theorem tendsto_hardSphereExchangeCoeff_nhds_zero (C : ℝ) {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) :
    Tendsto (hardSphereExchangeCoeff C m₁ m₂ T) (𝓝 0)
      (𝓝 (32 * C * Real.sqrt (Real.pi * collFactorGamma m₁ m₂ T) / (3 * (m₁ + m₂)))) := by
  rw [← hardSphereExchangeCoeff_zero C hm₁ hm₂ hT, hardSphereExchangeCoeff_apply,
    hardSphereDragFactor_zero]
  simpa only [hardSphereExchangeCoeff_def] using
    (tendsto_hardSphereDragFactor_nhds_zero (collFactorGamma_pos hm₁ hm₂ hT)).const_mul
      (4 * C / (Real.sqrt Real.pi * (m₁ + m₂) * (collFactorGamma m₁ m₂ T) ^ (3 / 2 : ℝ)))

private lemma continuous_multiMaxwellian {d : ℕ} (m n : ℝ) (u : VelSpace d) (T : ℝ) :
    Continuous (multiMaxwellian m n u T) := by
  rw [multiMaxwellian_def]; exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))

private lemma abs_multiMaxwellian {d : ℕ} {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (n : ℝ) (u v : VelSpace d) : |multiMaxwellian m n u T v| = multiMaxwellian m |n| u T v := by
  rw [multiMaxwellian_apply, multiMaxwellian_apply, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), abs_of_pos (Real.exp_pos _)]

private lemma integrable_one_add_norm_sq_multiMaxwellian {d : ℕ} {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T) (n : ℝ) (u : VelSpace d) :
    Integrable (fun v : VelSpace d ↦ (1 + ‖v‖ ^ 2) * multiMaxwellian m n u T v) volume := by
  simp_rw [show ∀ v : VelSpace d, (1 + ‖v‖ ^ 2) * multiMaxwellian m n u T v =
    multiMaxwellian m n u T v + ‖v‖ ^ 2 * multiMaxwellian m n u T v from fun _ ↦ by ring]
  exact (integrable_multiMaxwellian hm n u hT).add (integrable_norm_sq_multiMaxwellian hm n u hT)

private lemma integrable_vhs_one_multiMaxwellian_prod_fst {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (C n₁ n₂ : ℝ) (u₁ u₂ : VelSpace d) :
    Integrable (fun p : VelPair d ↦
      (C * ‖p.1 - p.2‖ * multiMaxwellian m₁ n₁ u₁ T p.1 *
        multiMaxwellian m₂ n₂ u₂ T p.2) • p.1) (volume.prod volume) := by
  have hcont : Continuous (fun p : VelPair d ↦
      (C * ‖p.1 - p.2‖ * multiMaxwellian m₁ n₁ u₁ T p.1 *
        multiMaxwellian m₂ n₂ u₂ T p.2) • p.1) :=
    (((continuous_const.mul (continuous_fst.sub continuous_snd).norm).mul
      ((continuous_multiMaxwellian m₁ n₁ u₁ T).comp continuous_fst)).mul
      ((continuous_multiMaxwellian m₂ n₂ u₂ T).comp continuous_snd)).smul continuous_fst
  have hdom : Integrable (fun p : VelPair d ↦
      (2 * |C| * ((1 + ‖p.1‖ ^ 2) * multiMaxwellian m₁ |n₁| u₁ T p.1)) *
        ((1 + ‖p.2‖ ^ 2) * multiMaxwellian m₂ |n₂| u₂ T p.2)) (volume.prod volume) := by
    simpa only [smul_eq_mul] using integrable_prod_smul
      ((integrable_one_add_norm_sq_multiMaxwellian hm₁ hT |n₁| u₁).const_mul (2 * |C|))
      (integrable_one_add_norm_sq_multiMaxwellian hm₂ hT |n₂| u₂)
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (norm_nonneg _), abs_multiMaxwellian hm₁ hT, abs_multiMaxwellian hm₂ hT]
  have hM₁ := multiMaxwellian_nonneg hm₁.le (abs_nonneg n₁) hT.le u₁ p.1
  have hM₂ := multiMaxwellian_nonneg hm₂.le (abs_nonneg n₂) hT.le u₂ p.2
  have hn1 : ‖p.1‖ ≤ 1 + ‖p.1‖ ^ 2 := by nlinarith [sq_nonneg (‖p.1‖ - 1)]
  have hn2 : ‖p.2‖ ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - 1)]
  have hpoly : ‖p.1 - p.2‖ * ‖p.1‖ ≤ 2 * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by
    have htr := mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2) (norm_nonneg p.1)
    have hmul := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  linarith [mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ |C| * multiMaxwellian m₁ |n₁| u₁ T p.1 * multiMaxwellian m₂ |n₂| u₂ T p.2
      by positivity)]

private lemma integrable_vhs_one_multiMaxwellian_prod_snd {d : ℕ} {m₁ m₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (C n₁ n₂ : ℝ) (u₁ u₂ : VelSpace d) :
    Integrable (fun p : VelPair d ↦
      (C * ‖p.1 - p.2‖ * multiMaxwellian m₁ n₁ u₁ T p.1 *
        multiMaxwellian m₂ n₂ u₂ T p.2) • p.2) (volume.prod volume) := by
  let μV : Measure (VelSpace d) := volume
  have hmp : MeasurePreserving Prod.swap (μV.prod μV) (μV.prod μV) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  refine ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
    (integrable_vhs_one_multiMaxwellian_prod_fst hm₂ hm₁ hT C n₂ n₁ u₂ u₁)).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change (C * ‖p.2 - p.1‖ * multiMaxwellian m₂ n₂ u₂ T p.2 *
      multiMaxwellian m₁ n₁ u₁ T p.1) • p.2 = _
  rw [norm_sub_rev]; congr 1; ring

/-- Integrability of the momentum loss integrand for hard-sphere interactions
(`vhsCollisionKernel C 1`) between two local Maxwellians in dimension $d \ge 1$. -/
theorem integrable_multiBoltzmannLossSmulIntegrand_vhs_one_multiMaxwellian {d : ℕ}
    {m₁ m₂ T : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (C n₁ n₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    Integrable (multiBoltzmannLossSmulIntegrand (vhsCollisionKernel C 1)
        (multiMaxwellian m₁ n₁ u₁ T) (multiMaxwellian m₂ n₂ u₂ T) id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  rw [show vhsCollisionKernel (d := d) C 1 = fun z _ ↦ C * ‖z‖ from
    funext₂ fun z σ ↦ vhsCollisionKernel_one C z σ]
  exact integrable_multiBoltzmannLossSmulIntegrand_id_of_prod
    (integrable_vhs_one_multiMaxwellian_prod_fst hm₁ hm₂ hT C n₁ n₂ u₁ u₂)

/-- Integrability of the momentum gain integrand for hard-sphere interactions
(`vhsCollisionKernel C 1`) between two local Maxwellians in dimension $d \ge 1$. -/
theorem integrable_multiBoltzmannGainSmulIntegrand_vhs_one_multiMaxwellian {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ T : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (C n₁ n₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ (vhsCollisionKernel C 1)
        (multiMaxwellian m₁ n₁ u₁ T) (multiMaxwellian m₂ n₂ u₂ T) id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  rw [show vhsCollisionKernel (d := d) C 1 = fun z _ ↦ C * ‖z‖ from
    funext₂ fun z σ ↦ vhsCollisionKernel_one C z σ]
  exact integrable_multiBoltzmannGainSmulIntegrand_id_of_radial (b := fun z ↦ C * ‖z‖)
    hd (add_pos hm₁ hm₂).ne' (continuous_const.mul continuous_norm).measurable
    (fun _ _ h ↦ by rw [h])
    (continuous_multiMaxwellian m₁ n₁ u₁ T).measurable.aemeasurable
    (continuous_multiMaxwellian m₂ n₂ u₂ T).measurable.aemeasurable
    (integrable_vhs_one_multiMaxwellian_prod_fst hm₁ hm₂ hT C n₁ n₂ u₁ u₂)
    (integrable_vhs_one_multiMaxwellian_prod_snd hm₁ hm₂ hT C n₁ n₂ u₁ u₂)

/-- Exact three-dimensional hard-sphere momentum exchange rate between two equal-temperature
multi-species local Maxwellians ($B(z, \sigma) = C \lVert z \rVert$). -/
theorem momentum_integral_multiBoltzmannCollisionOp_hardSphere_three
    {m₁ m₂ T C : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) (hC : 0 ≤ C)
    (n₁ n₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ (vhsCollisionKernel C 1)
        (multiMaxwellian m₁ n₁ u₁ T) (multiMaxwellian m₂ n₂ u₂ T) v) • v) =
      -(hardSphereExchangeCoeff C m₁ m₂ T (u₁ - u₂) * (m₁ * n₁) * (m₂ * n₂)) • (u₁ - u₂) := by
  have hd : 1 ≤ (3 : ℕ) := by decide
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hγ : 0 < collFactorGamma m₁ m₂ T := collFactorGamma_pos hm₁ hm₂ hT
  have hB_trans :=
    IsBoltzmannCollisionKernel.ae_multiSigmaTransform
      hd (isBoltzmannCollisionKernel_vhsCollisionKernel_one hC 3) hm
  have hGain :=
    integrable_multiBoltzmannGainSmulIntegrand_vhs_one_multiMaxwellian hd hm₁ hm₂ hT C n₁ n₂ u₁ u₂
  have hLoss :=
    integrable_multiBoltzmannLossSmulIntegrand_vhs_one_multiMaxwellian hm₁ hm₂ hT C n₁ n₂ u₁ u₂
  rw [show vhsCollisionKernel (d := 3) C 1 = fun z _ ↦ C * ‖z‖ from
    funext₂ fun z σ ↦ vhsCollisionKernel_one C z σ] at hB_trans hGain hLoss ⊢
  rw [momentum_integral_multiBoltzmannCollisionOp_const_sigma hd hm hB_trans hGain hLoss]
  have hint_rel : Integrable (fun w : VelSpace 3 ↦
      (C * ‖w‖ * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w) volume :=
    ((integrable_norm_smul_exp_neg_sub_sq_fin_three hγ (u₁ - u₂)).smul C).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_smul, mul_assoc])
  rw [integral_prod_multiMaxwellian_smul_sub_eq hm₁ hm₂ hT n₁ n₂ u₁ u₂ hint_rel]
  have hrel_eval : (∫ w : VelSpace 3,
        (C * ‖w‖ * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w) =
      (C * hardSphereDragFactor (collFactorGamma m₁ m₂ T) (u₁ - u₂)) • (u₁ - u₂) := by
    simp_rw [show ∀ w : VelSpace 3,
      (C * ‖w‖ * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w =
        C • ((‖w‖ * Real.exp (-‖w - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T)) • w) from
      fun _ ↦ by rw [smul_smul, mul_assoc]]
    rw [integral_smul, integral_norm_smul_exp_neg_sub_sq_fin_three hγ (u₁ - u₂), smul_smul]
  rw [hrel_eval, KineticTransport.sphereArea_three, smul_smul, smul_smul]; congr 1
  have hpi_rpow : (Real.pi * collFactorGamma m₁ m₂ T) ^ (((3 : ℕ) : ℝ) / 2) =
      Real.pi * Real.sqrt Real.pi * (collFactorGamma m₁ m₂ T) ^ (3 / 2 : ℝ) := by
    rw [show (((3 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) by norm_num, Real.mul_rpow Real.pi_pos.le hγ.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpi_rpow, hardSphereExchangeCoeff_apply, collReducedMass_def]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hm,
    (Real.rpow_pos_of_pos hγ (3 / 2 : ℝ)).ne']

end HardSphereExchange

end PaperLib.Analysis.PDE.MultiSpeciesBoltzmann
