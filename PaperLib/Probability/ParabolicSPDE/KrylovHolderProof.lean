module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Probability.ParabolicSPDE.KrylovBesselCalculus
import PaperLib.Probability.ParabolicSPDE.KrylovBesselPairing
import PaperLib.Probability.ParabolicSPDE.KrylovGradPairing
import PaperLib.Probability.ParabolicSPDE.KrylovHolderSpatial
import PaperLib.Probability.ParabolicSPDE.KrylovMartingaleBDG
import PaperLib.Probability.ParabolicSPDE.KrylovMollifier
import PaperLib.Probability.ParabolicSPDE.KrylovStochasticMorrey
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof of Krylov's Parabolic Sobolev–Hölder Embedding Theorem

Establishes the complete proof under standard Lean axioms of
`ProbabilityTheory.krylov_parabolic_sobolev_holder`
uniformly across all dimensions `d : ℕ` (including `d = 0`) by combining:
1. Spatial $L^p$ increment modulus of order $s$ from the Bessel-potential lift $v = G_s * g$
   (`KrylovHolderSpatial`).
2. Smooth radial mollification error bound $\|v - v * \eta_\varepsilon\|_{L^p} \le C \varepsilon^s$
   (`KrylovHolderSpatial`).
3. Temporal $L^p$ increment modulus of the mollified field $v * \eta_{\sqrt{\tau}}$ via the
   weak SPDE identity, weak-to-Bessel pairings for $\Delta v$, $\kappa$, $\mathrm{div}\, f$,
   and $\sigma_1, \sigma_2$, continuous-time BDG, and optimal $L^1$ mollifier scaling.
4. Stochastic parabolic Morrey–Slobodeckij finiteness under $3 \alpha < s - (d + 2) / p$.

## Main declarations

* `ProbabilityTheory.krylov_parabolic_sobolev_holder_proof`: end-to-end pure-proof in Lean with
  standard axioms invoked
  directly by `ProbabilityTheory.krylov_parabolic_sobolev_holder`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal Laplacian NNReal Topology

namespace ProbabilityTheory

/-! ### Temporal $L^p$ modulus of the mollified weak SPDE solution -/

section TemporalModulus

private lemma lintegral_add_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ≥0∞} (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    (∫⁻ a, (f₁ a + f₂ a + f₃ a) ∂μ) =
      (∫⁻ a, f₁ a ∂μ) + (∫⁻ a, f₂ a ∂μ) + (∫⁻ a, f₃ a ∂μ) := by
  have h12 : Measurable (fun a ↦ f₁ a + f₂ a) := h₁.add h₂
  rw [lintegral_add_left h12, lintegral_add_left h₁]

private lemma lintegral_add_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ≥0∞} (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    (∫⁻ a, (f₁ a + f₂ a + f₃ a + f₄ a) ∂μ) =
      (∫⁻ a, f₁ a ∂μ) + (∫⁻ a, f₂ a ∂μ) + (∫⁻ a, f₃ a ∂μ) + (∫⁻ a, f₄ a ∂μ) := by
  have h12 : Measurable (fun a ↦ f₁ a + f₂ a) := h₁.add h₂
  have h123 : Measurable (fun a ↦ f₁ a + f₂ a + f₃ a) := h12.add h₃
  rw [lintegral_add_left h123, lintegral_add_left h12, lintegral_add_left h₁]

private lemma measurable_fix_ωx {E : Type*} [MeasurableSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hS : Measurable (fun q : ℝ≥0 × Ω × E ↦ S q.1 q.2.1 q.2.2)) (ω : Ω) (x : E) :
    Measurable (fun r : ℝ≥0 ↦ S r ω x) :=
  hS.comp (measurable_id.prodMk (measurable_const (a := (ω, x))))

private lemma measurable_lintegral_Ioc_ω {E : Type*} [MeasurableSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {t τ : ℝ≥0} {p : ℝ} {S : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hS : Measurable (fun q : ℝ≥0 × Ω × E ↦ S q.1 q.2.1 q.2.2)) (x : E) :
    Measurable (fun ω : Ω ↦ (∫⁻ r in Ioc t (t + τ), S r ω x ∂nnvolume) ^ p) :=
  ((hS.comp (measurable_snd.prodMk
    (measurable_fst.prodMk (measurable_const (a := x))))).lintegral_prod_right').pow_const p

/-- Temporal $L^p$ increment modulus for the mollified weak SPDE solution
`vMoll (√τ) t ω x = ∫ y, v t ω y * mollifierTest E (√τ) x y`. -/
private lemma temporal_modulus_of_mollified_spde
    {d : ℕ} {p s : ℝ} {T : ℝ≥0}
    (hp : 2 ≤ p) (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P]
    {β w : ℕ → ℝ≥0 → Ω → ℝ}
    {κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    {v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_sm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2.1 q.2.2))
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
        IsCylindricalWienerIntegral ℱ P T β (fun r ω k ↦ ∫ x, σ₁ r ω k x * φ x) (I₁ φ) ∧
        IsCylindricalWienerIntegral ℱ P T w (fun r ω k ↦ ∫ x, σ₂ r ω k x * φ x) (I₂ φ) ∧
        (∀ r ≤ T, ∀ ω,
          (∀ k : ℕ, Integrable (fun x ↦ σ₁ r ω k x * φ x) volume ∧
            Integrable (fun x ↦ σ₂ r ω k x * φ x) volume) ∧
          Integrable (fun x ↦ v r ω x * φ x) volume ∧
          Integrable (fun x ↦ v r ω x * Δ φ x) volume ∧
          Integrable (fun x ↦ κ r ω x * φ x) volume ∧
          Integrable (fun x ↦ fderiv ℝ φ x (f r ω x)) volume) ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P,
          IntegrableOn (fun r ↦ (∫ x, v r ω x * Δ φ x) +
            (∫ x, κ r ω x * φ x) - (∫ x, fderiv ℝ φ x (f r ω x)))
            (Ioc (0 : ℝ≥0) t) nnvolume ∧
          (∫ x, v t ω x * φ x) =
            (∫ r in Ioc (0 : ℝ≥0) t, ((∫ x, v r ω x * Δ φ x) +
              (∫ x, κ r ω x * φ x) - (∫ x, fderiv ℝ φ x (f r ω x))) ∂nnvolume) +
              I₁ φ t ω + I₂ φ t ω)
    (hg_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hg_meas : ∀ t ω, AEStronglyMeasurable (g t ω) volume)
    (hg_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hvg : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = besselPotentialOp s (g t ω) x)
    (hκ_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselPotentialOp (2 - s) (κ q.1 q.2.1) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hκ_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖besselPotentialOp (2 - s) (κ t ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hf_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselGradPotentialOp (2 - s) (f q.1 q.2.1) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hf_meas : ∀ t ω, AEStronglyMeasurable (besselGradPotentialOp (2 - s) (f t ω)) volume)
    (hf_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖besselGradPotentialOp (2 - s) (f t ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hσ₁_joint : ∀ k : ℕ, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselPotentialOp (1 - s) (σ₁ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hσ₁_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖besselPotentialOp (1 - s) (σ₁ t ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P) < ⊤)
    (hσ₂_joint : ∀ k : ℕ, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselPotentialOp (1 - s) (σ₂ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hσ₂_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖besselPotentialOp (1 - s) (σ₂ t ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P) < ⊤)
    (hpot_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ besselKernel (2 - s) (x - y) * κ r ω y) volume ∧
        Integrable (fun y ↦ fderiv ℝ (besselKernel (2 - s)) (x - y) (f r ω y)) volume ∧
        (∀ k : ℕ, Integrable (fun y ↦ besselKernel (1 - s) (x - y) * σ₁ r ω k y) volume) ∧
        (∀ k : ℕ, Integrable (fun y ↦ besselKernel (1 - s) (x - y) * σ₂ r ω k y) volume)) :
    ∃ C_t : ℝ≥0∞, C_t ≠ ⊤ ∧ ∀ τ ∈ Ioc (0 : ℝ≥0) (min 1 T),
      (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖(∫ y : EuclideanSpace ℝ (Fin d),
            v (t + τ) ω y * KrylovBessel.mollifierTest _ (Real.sqrt (τ : ℝ)) x y) -
          (∫ y : EuclideanSpace ℝ (Fin d),
            v t ω y * KrylovBessel.mollifierTest _ (Real.sqrt (τ : ℝ)) x y)‖ₑ ^ p
        ∂volume ∂nnvolume ∂P) ≤
      C_t * (ENNReal.ofReal (Real.sqrt (τ : ℝ))) ^ (p * s) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have h1s_lt2 : 1 - s < 2 := by linarith
  have h2s_gt1 : 1 < 2 - s := by linarith
  have h2s_pos : 0 < 2 - s := by linarith
  have h2s_lt2 : 2 - s < 2 := by linarith
  obtain ⟨g', hg'_sm, hg'_ae⟩ := ae_mk_of_aestronglyMeasurable hg_joint
  obtain ⟨κ', hκ'_sm, hκ'_ae⟩ := ae_mk_of_aestronglyMeasurable hκ_joint
  obtain ⟨f', hf'_sm, hf'_ae⟩ := ae_mk_of_aestronglyMeasurable hf_joint
  obtain ⟨σ₁', hσ₁'_sm, hσ₁'_ae⟩ := ae_mk_seq_of_aestronglyMeasurable hσ₁_joint
  obtain ⟨σ₂', hσ₂'_sm, hσ₂'_ae⟩ := ae_mk_seq_of_aestronglyMeasurable hσ₂_joint
  have hnorm_eq : ∀ {F : ℝ≥0 → Ω → E → ℝ} {F' : ℝ≥0 × Ω × E → ℝ},
      (∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ᵐ z : E ∂volume, F r ω z = F' (r, ω, z)) →
      (∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖F' (r, ω, z)‖ₑ ^ p ∂volume ∂nnvolume ∂P) =
        ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖F r ω z‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    intro F F' hae
    refine lintegral_congr_ae (hae.mono fun ω hω ↦ lintegral_congr_ae ?_)
    exact (ae_restrict_of_ae hω).mono fun r hr ↦
      lintegral_congr_ae (hr.mono fun z hz ↦ by dsimp only; rw [hz])
  have hseq_norm_eq : ∀ {G : ℝ≥0 → Ω → ℕ → E → ℝ} {G' : ℕ → ℝ≥0 × Ω × E → ℝ},
      (∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ k : ℕ, ∀ᵐ z : E ∂volume, G r ω k z = G' k (r, ω, z)) →
      (∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E,
          (∑' k : ℕ, ‖G' k (r, ω, z)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) =
        ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E,
          (∑' k : ℕ, ‖G r ω k z‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
    intro G G' hae
    refine lintegral_congr_ae (hae.mono fun ω hω ↦ lintegral_congr_ae ?_)
    exact (ae_restrict_of_ae hω).mono fun r hr ↦
      lintegral_congr_ae ((ae_all_iff.mpr hr).mono fun z hz ↦ by
        dsimp only; congr 1; exact tsum_congr fun k ↦ by rw [hz k])
  let M_g : ℝ≥0∞ := ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖g' (r, ω, z)‖ₑ ^ p
    ∂volume ∂nnvolume ∂P
  let M_κ : ℝ≥0∞ := ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖κ' (r, ω, z)‖ₑ ^ p
    ∂volume ∂nnvolume ∂P
  let M_f : ℝ≥0∞ := ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖f' (r, ω, z)‖ₑ ^ p
    ∂volume ∂nnvolume ∂P
  let M_σ₁ : ℝ≥0∞ := ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E,
    (∑' k : ℕ, ‖σ₁' k (r, ω, z)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
  let M_σ₂ : ℝ≥0∞ := ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E,
    (∑' k : ℕ, ‖σ₂' k (r, ω, z)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
  have hM_g : M_g < ⊤ := by dsimp only [M_g]; rw [hnorm_eq hg'_ae]; exact hg_lp
  have hM_κ : M_κ < ⊤ := by dsimp only [M_κ]; rw [hnorm_eq hκ'_ae]; exact hκ_lp
  have hM_f : M_f < ⊤ := by dsimp only [M_f]; rw [hnorm_eq hf'_ae]; exact hf_lp
  have hM_σ₁ : M_σ₁ < ⊤ := by dsimp only [M_σ₁]; rw [hseq_norm_eq hσ₁'_ae]; exact hσ₁_lp
  have hM_σ₂ : M_σ₂ < ⊤ := by dsimp only [M_σ₂]; rw [hseq_norm_eq hσ₂'_ae]; exact hσ₂_lp
  have hae_fin_field : ∀ {F : ℝ≥0 → Ω → E → ℝ} {F' : ℝ≥0 × Ω × E → ℝ},
      StronglyMeasurable F' →
      (∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ᵐ z : E ∂volume, F r ω z = F' (r, ω, z)) →
      (∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖F' (r, ω, z)‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤ →
      ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
        ∫⁻ z : E, ‖F r ω z‖ₑ ^ p ∂volume < ⊤ := by
    intro F F' hF' hae hlt
    have hm1 : Measurable (fun q : (Ω × ℝ≥0) × E ↦ ‖F' (q.1.2, q.1.1, q.2)‖ₑ ^ p) :=
      (hF'.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
    have hm2 : Measurable (fun q : Ω × ℝ≥0 ↦ ∫⁻ z : E, ‖F' (q.2, q.1, z)‖ₑ ^ p ∂volume) :=
      hm1.lintegral_prod_right'
    have hω_fin : ∀ᵐ ω ∂P, ∫⁻ r in Ioc (0 : ℝ≥0) T,
        ∫⁻ z : E, ‖F' (r, ω, z)‖ₑ ^ p ∂volume ∂nnvolume < ⊤ :=
      ae_lt_top hm2.lintegral_prod_right' hlt.ne
    filter_upwards [hae, hω_fin] with ω hω_eq hω_lt
    filter_upwards [ae_restrict_of_ae hω_eq,
      ae_lt_top (hm2.comp ((measurable_const (a := ω)).prodMk measurable_id)) hω_lt.ne]
      with r hr_eq hr_lt
    exact (lintegral_congr_ae (hr_eq.mono fun z hz ↦
      congrArg (fun a : ℝ ↦ ‖a‖ₑ ^ p) hz)).trans_lt hr_lt
  have hg_fin_ae := hae_fin_field hg'_sm hg'_ae hM_g
  have hf_fin_ae := hae_fin_field hf'_sm hf'_ae hM_f
  have hloc_κ : ∀ r ≤ T, ∀ ω, LocallyIntegrable (κ r ω) volume := fun r hr ω ↦
    KrylovBessel.locallyIntegrable_of_integrable_mul_test fun φ hφ hc ↦
      ((hweak φ ⟨hφ, hc⟩).2.2.1 r hr ω).2.2.2.1
  have hloc_f : ∀ r ≤ T, ∀ ω, LocallyIntegrable (f r ω) volume := fun r hr ω ↦
    KrylovBessel.locallyIntegrable_of_integrable_fderiv_test fun φ hφ hc ↦
      ((hweak φ ⟨hφ, hc⟩).2.2.1 r hr ω).2.2.2.2
  have hloc_σ₁ : ∀ r ≤ T, ∀ ω k, LocallyIntegrable (σ₁ r ω k) volume := fun r hr ω k ↦
    KrylovBessel.locallyIntegrable_of_integrable_mul_test fun φ hφ hc ↦
      (((hweak φ ⟨hφ, hc⟩).2.2.1 r hr ω).1 k).1
  have hloc_σ₂ : ∀ r ≤ T, ∀ ω k, LocallyIntegrable (σ₂ r ω k) volume := fun r hr ω k ↦
    KrylovBessel.locallyIntegrable_of_integrable_mul_test fun φ hφ hc ↦
      (((hweak φ ⟨hφ, hc⟩).2.2.1 r hr ω).1 k).2
  obtain ⟨C_Δ, hC_Δ0, hC_Δ⟩ :=
    KrylovBessel.exists_integral_abs_besselPotentialOp_laplacian_mollifier_le E hs₀ (by linarith)
  obtain ⟨C_2, hC_20, hC_2⟩ :=
    KrylovBessel.exists_integral_abs_besselInvTest_mollifier_le (E := E) h2s_pos h2s_lt2
  obtain ⟨C_1, hC_10, hC_1⟩ :=
    KrylovBessel.exists_integral_abs_besselInvTest_mollifier_le (E := E) h1s_pos h1s_lt2
  let C_bdg : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (1 + p * (p + 5) / 2))
  let C_t : ℝ≥0∞ := (4 : ℝ≥0∞) ^ p *
    ((4 : ℝ≥0∞) ^ p * ((ENNReal.ofReal C_Δ) ^ p * M_g +
        (ENNReal.ofReal C_2) ^ p * M_κ + (ENNReal.ofReal C_2) ^ p * M_f) +
      C_bdg * (ENNReal.ofReal C_1) ^ p * M_σ₁ + C_bdg * (ENNReal.ofReal C_1) ^ p * M_σ₂)
  have h4p_ne : (4 : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top
  have hbdg_ne : C_bdg ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC_t_ne : C_t ≠ ⊤ := by
    have h1 : (ENNReal.ofReal C_Δ) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have h2 : (ENNReal.ofReal C_2) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have h3 : (ENNReal.ofReal C_1) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top h4p_ne (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top h4p_ne (ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top h1 hM_g.ne, ENNReal.mul_ne_top h2 hM_κ.ne⟩,
            ENNReal.mul_ne_top h2 hM_f.ne⟩),
          ENNReal.mul_ne_top (ENNReal.mul_ne_top hbdg_ne h3) hM_σ₁.ne⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hbdg_ne h3) hM_σ₂.ne⟩)
  refine ⟨C_t, hC_t_ne, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ.1
  have hτ1 : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ.2.trans (min_le_left 1 T)
  have hτT : τ ≤ T := hτ.2.trans (min_le_right 1 T)
  let ε : ℝ := Real.sqrt (τ : ℝ)
  have hε0 : 0 < ε := Real.sqrt_pos.mpr hτ_pos
  have hε1 : ε ≤ 1 := Real.sqrt_le_one.mpr hτ1
  have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε0, hε1⟩
  have hτ_eq_ε2 : (τ : ℝ≥0∞) = (ENNReal.ofReal ε) ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hε0.le zero_le_two, Real.rpow_two,
      Real.sq_sqrt hτ_pos.le, ENNReal.ofReal_coe_nnreal]
  let vM : ℝ≥0 → Ω → E → ℝ := fun t ω x ↦
    ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y
  have hvM_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω × E ↦ vM q.1 q.2.1 q.2.2) := by
    have hprod : StronglyMeasurable (fun q : (ℝ≥0 × Ω × E) × E ↦
        v q.1.1 q.1.2.1 q.2 * KrylovBessel.mollifier E ε (q.1.2.2 - q.2)) :=
      (hv_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd))).mul
        (((KrylovBessel.contDiff_mollifier E ε).continuous.measurable.comp
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub
            measurable_snd)).stronglyMeasurable)
    exact hprod.integral_prod_right'
  have hswap_outer : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
        ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) =
      ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
        ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂P ∂volume ∂nnvolume := by
    have hm1 : Measurable (fun q : (Ω × ℝ≥0) × E ↦
        ‖vM (q.1.2 + τ) q.1.1 q.2 - vM q.1.2 q.1.1 q.2‖ₑ ^ p) :=
      (((hvM_sm.measurable.comp
        (((measurable_snd.comp measurable_fst).add measurable_const).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).sub
        (hvM_sm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).eNorm).pow_const p
    rw [lintegral_lintegral_swap hm1.lintegral_prod_right'.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    exact lintegral_lintegral_swap
      (hm1.comp ((measurable_fst.prodMk (measurable_const (a := t))).prodMk
        measurable_snd)).aemeasurable
  rw [hswap_outer]
  let K_Δ : E → ℝ := besselPotentialOp s (Δ (KrylovBessel.mollifier E ε))
  let K_2 : E → ℝ := KrylovBessel.besselInvTest (2 - s) (KrylovBessel.mollifier E ε)
  let K_1 : E → ℝ := KrylovBessel.besselInvTest (1 - s) (KrylovBessel.mollifier E ε)
  have hK_Δ_m : Measurable K_Δ :=
    measurable_besselPotentialOp s
      ((KrylovBessel.contDiff_mollifier E ε).of_le (by simp)).continuous_laplacian.measurable
  have hK_2_m : Measurable K_2 :=
    (KrylovBessel.contDiff_besselInvTest h2s_lt2 (KrylovBessel.contDiff_mollifier E ε)
      (KrylovBessel.hasCompactSupport_mollifier E hε0)).continuous.measurable
  have hK_1_m : Measurable K_1 :=
    (KrylovBessel.contDiff_besselInvTest h1s_lt2 (KrylovBessel.contDiff_mollifier E ε)
      (KrylovBessel.hasCompactSupport_mollifier E hε0)).continuous.measurable
  let S_g : ℝ≥0 → Ω → E → ℝ≥0∞ := fun r ω x ↦
    ∫⁻ z : E, ‖K_Δ (x - z)‖ₑ * ‖g' (r, ω, z)‖ₑ ∂volume
  let S_κ : ℝ≥0 → Ω → E → ℝ≥0∞ := fun r ω x ↦
    ∫⁻ z : E, ‖K_2 (x - z)‖ₑ * ‖κ' (r, ω, z)‖ₑ ∂volume
  let S_f : ℝ≥0 → Ω → E → ℝ≥0∞ := fun r ω x ↦
    ∫⁻ z : E, ‖K_2 (x - z)‖ₑ * ‖f' (r, ω, z)‖ₑ ∂volume
  let H_1 : ℝ≥0 → Ω → E → ℝ≥0∞ := fun r ω x ↦
    ∑' k : ℕ, (∫⁻ z : E, ‖K_1 (x - z)‖ₑ * ‖σ₁' k (r, ω, z)‖ₑ ∂volume) ^ (2 : ℝ)
  let H_2 : ℝ≥0 → Ω → E → ℝ≥0∞ := fun r ω x ↦
    ∑' k : ℕ, (∫⁻ z : E, ‖K_1 (x - z)‖ₑ * ‖σ₂' k (r, ω, z)‖ₑ ∂volume) ^ (2 : ℝ)
  have hS_g_joint : Measurable (fun q : ℝ≥0 × Ω × E ↦ S_g q.1 q.2.1 q.2.2) :=
    measurable_conv_enorm hK_Δ_m hg'_sm.measurable
  have hS_κ_joint : Measurable (fun q : ℝ≥0 × Ω × E ↦ S_κ q.1 q.2.1 q.2.2) :=
    measurable_conv_enorm hK_2_m hκ'_sm.measurable
  have hS_f_joint : Measurable (fun q : ℝ≥0 × Ω × E ↦ S_f q.1 q.2.1 q.2.2) :=
    measurable_conv_enorm hK_2_m hf'_sm.measurable
  have hH_1_joint : Measurable (fun q : ℝ≥0 × Ω × E ↦ H_1 q.1 q.2.1 q.2.2) :=
    Measurable.tsum fun k ↦ (measurable_conv_enorm hK_1_m (hσ₁'_sm k).measurable).pow_const (2 : ℝ)
  have htx_bound : ∀ t ∈ Ioc (0 : ℝ≥0) (T - τ), ∀ x : E,
      (∫⁻ ω, ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂P) ≤
      (4 : ℝ≥0∞) ^ p *
        ((4 : ℝ≥0∞) ^ p *
            ((∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p ∂P) +
             (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p ∂P) +
             (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p ∂P)) +
          C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_1 r ω x ∂nnvolume) ^ (p / 2) ∂P) +
          C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_2 r ω x ∂nnvolume) ^ (p / 2) ∂P)) := by
    intro t ht x
    have ht_le_T : t ≤ T := ht.2.trans tsub_le_self
    have htτ_le_T : t + τ ≤ T := add_le_of_le_tsub_right_of_le hτT ht.2
    have hsub_Ioc : Ioc t (t + τ) ⊆ Ioc (0 : ℝ≥0) T := Ioc_subset_Ioc ht.1.le htτ_le_T
    let φ : E → ℝ := KrylovBessel.mollifierTest E ε x
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := KrylovBessel.contDiff_mollifierTest E ε x
    have hφ_cs : HasCompactSupport φ := KrylovBessel.hasCompactSupport_mollifierTest E hε0 x
    have hφ_supp : tsupport φ ⊆ closedBall x (1 / 2) :=
      (KrylovBessel.tsupport_mollifierTest_subset E hε0 x).trans
        (Metric.closedBall_subset_closedBall (by linarith))
    have hφ_rad : ∀ u v : E, ‖u - x‖ = ‖v - x‖ → φ u = φ v := fun u v huv ↦
      KrylovBessel.mollifier_radial E ε (by rwa [norm_sub_rev x u, norm_sub_rev x v])
    have hφ_inv_bd : ∀ {β : ℝ}, β < 2 →
        ∃ M : ℝ, ∀ z : E, |KrylovBessel.besselInvTest β φ z| ≤ M := fun hβ₂ ↦ by
      obtain ⟨M₁, hM₁⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
      obtain ⟨M₂, hM₂⟩ :=
        (hφ_cd.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support
          hφ_cs.laplacian
      exact ⟨M₁ + M₂, fun z ↦ KrylovBessel.abs_besselInvTest_le hβ₂
        (fun y ↦ (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))) z⟩
    obtain ⟨M_inv2, hM_inv2⟩ := hφ_inv_bd h2s_lt2
    obtain ⟨hI₁, hI₂, _, heq_all⟩ := hweak φ ⟨hφ_cd, hφ_cs⟩
    let D : ℝ≥0 → Ω → ℝ := fun r ω ↦
      (∫ y : E, v r ω y * Δ φ y) + (∫ y : E, κ r ω y * φ y) - (∫ y : E, fderiv ℝ φ y (f r ω y))
    have hdiff_ae : ∀ᵐ ω ∂P,
        vM (t + τ) ω x - vM t ω x =
          (∫ r in Ioc t (t + τ), D r ω ∂nnvolume) +
            (I₁ φ (t + τ) ω - I₁ φ t ω) + (I₂ φ (t + τ) ω - I₂ φ t ω) := by
      filter_upwards [heq_all (t + τ) htτ_le_T, heq_all t ht_le_T] with ω hω1 hω2
      have hunion : Ioc (0 : ℝ≥0) (t + τ) = Ioc (0 : ℝ≥0) t ∪ Ioc t (t + τ) :=
        (Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add).symm
      have hint_sub : ∫ r in Ioc (0 : ℝ≥0) (t + τ), D r ω ∂nnvolume =
          (∫ r in Ioc (0 : ℝ≥0) t, D r ω ∂nnvolume) +
            (∫ r in Ioc t (t + τ), D r ω ∂nnvolume) := by
        rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          hω2.1 (hω1.1.mono_set (Ioc_subset_Ioc zero_le le_rfl))]
      change (∫ y : E, v (t + τ) ω y * φ y) - (∫ y : E, v t ω y * φ y) = _
      rw [hω1.2, hω2.2, hint_sub]
      ring
    have hD_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Ioc t (t + τ))),
        ‖D r ω‖ₑ ≤ S_g r ω x + S_κ r ω x + S_f r ω x := by
      filter_upwards [hvg, hg'_ae, hg_fin_ae, hκ'_ae, hf'_ae, hf_fin_ae, hpot_ae]
        with ω hω_v hω_g hω_gfin hω_κ hω_f hω_ffin hω_pot
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioc hω_v,
        ae_restrict_of_ae hω_g, ae_restrict_of_ae_restrict_of_subset hsub_Ioc hω_gfin,
        ae_restrict_of_ae hω_κ, ae_restrict_of_ae hω_f,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioc hω_ffin,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioc hω_pot,
        ae_restrict_mem measurableSet_Ioc]
        with r hr_v hr_g hr_gfin hr_κ hr_f hr_ffin hr_pot hr_mem
      have hrT : r ≤ T := hr_mem.2.trans htτ_le_T
      have h1 : ∫ y : E, v r ω y * Δ φ y = ∫ z : E, K_Δ (x - z) * g' (r, ω, z) := by
        rw [KrylovBessel.pairing_besselPotential_laplacian hs₀ hp1 hr_v (hg_meas r ω) hr_gfin
          (hφ_cd.of_le (by simp)) hφ_cs]
        refine integral_congr_ae (hr_g.mono fun z hz ↦ ?_)
        dsimp only [K_Δ, φ]
        rw [besselPotentialOp_laplacian_mollifierTest x z, hz]
      have hφ_eq : φ = fun y ↦ KrylovBessel.mollifier E ε (x - y) :=
        funext (KrylovBessel.mollifierTest_apply E ε x)
      have h2 : ∫ y : E, κ r ω y * φ y = ∫ z : E, K_2 (x - z) * κ' (r, ω, z) := by
        rw [KrylovBessel.pairing_besselPotential_scalar h2s_pos h2s_lt2 (hφ_cd.of_le (by simp))
          hφ_supp (hloc_κ r hrT ω) (hr_pot.mono fun z hz ↦ hz.1)]
        refine integral_congr_ae (hr_κ.mono fun z hz ↦ ?_)
        dsimp only [K_2]
        rw [hφ_eq, KrylovBessel.besselInvTest_translate (KrylovBessel.mollifier_neg E ε) x z, hz]
      have hpair_f : Integrable (fun z : E ↦
          KrylovBessel.besselInvTest (2 - s) φ z *
            besselGradPotentialOp (2 - s) (f r ω) z) volume :=
        KrylovBessel.integrable_mul_of_lintegral_rpow_lt_top hp1
          (KrylovBessel.integrable_besselInvTest h2s_lt2 (hφ_cd.of_le (by simp)) hφ_cs)
          hM_inv2 (hf_meas r ω) hr_ffin
      have h3 : ∫ y : E, fderiv ℝ φ y (f r ω y) = - ∫ z : E, K_2 (x - z) * f' (r, ω, z) := by
        rw [KrylovBessel.pairing_besselGradPotential h2s_gt1 h2s_lt2 hφ_cd hφ_supp hφ_rad
          (hloc_f r hrT ω) (hr_pot.mono fun z hz ↦ hz.2.1) hpair_f]
        congr 1
        refine integral_congr_ae (hr_f.mono fun z hz ↦ ?_)
        dsimp only [K_2]
        rw [hφ_eq, KrylovBessel.besselInvTest_translate (KrylovBessel.mollifier_neg E ε) x z, hz]
      have hD_eq : D r ω = (∫ z : E, K_Δ (x - z) * g' (r, ω, z)) +
          (∫ z : E, K_2 (x - z) * κ' (r, ω, z)) + (∫ z : E, K_2 (x - z) * f' (r, ω, z)) := by
        dsimp only [D]; rw [h1, h2, h3]; ring
      rw [hD_eq]
      refine ((eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add ?_ ?_) ?_)
      · exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun z ↦ by rw [eNorm_mul])
      · exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun z ↦ by rw [eNorm_mul])
      · exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun z ↦ by rw [eNorm_mul])
    have hpt_ae : ∀ᵐ ω ∂P,
        ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ≤
          (4 : ℝ≥0∞) ^ p *
            ((4 : ℝ≥0∞) ^ p *
                ((∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p +
                 (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p +
                 (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p) +
              ‖I₁ φ (t + τ) ω - I₁ φ t ω‖ₑ ^ p +
              ‖I₂ φ (t + τ) ω - I₂ φ t ω‖ₑ ^ p) := by
      filter_upwards [hdiff_ae, hD_ae] with ω hω_diff hω_D
      have hD_int : ‖∫ r in Ioc t (t + τ), D r ω ∂nnvolume‖ₑ ^ p ≤
          (4 : ℝ≥0∞) ^ p *
            ((∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p +
             (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p +
             (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p) := by
        have h1 : ‖∫ r in Ioc t (t + τ), D r ω ∂nnvolume‖ₑ ≤
            (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) +
            (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) +
            (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hω_D).trans ?_)
          rw [lintegral_add_three (measurable_fix_ωx hS_g_joint ω x)
            (measurable_fix_ωx hS_κ_joint ω x)]
        exact (ENNReal.rpow_le_rpow h1 hp0.le).trans
          (by simpa [ENNReal.zero_rpow_of_pos hp0] using ennreal_add_four_rpow_le hp0.le _ _ _ 0)
      rw [hω_diff]
      have h4 : ‖(∫ r in Ioc t (t + τ), D r ω ∂nnvolume) + (I₁ φ (t + τ) ω - I₁ φ t ω) +
          (I₂ φ (t + τ) ω - I₂ φ t ω)‖ₑ ^ p ≤
          (4 : ℝ≥0∞) ^ p * (‖∫ r in Ioc t (t + τ), D r ω ∂nnvolume‖ₑ ^ p +
            ‖I₁ φ (t + τ) ω - I₁ φ t ω‖ₑ ^ p + ‖I₂ φ (t + τ) ω - I₂ φ t ω‖ₑ ^ p) := by
        simpa [ENNReal.zero_rpow_of_pos hp0] using enorm_add_four_rpow_le hp0.le
          (∫ r in Ioc t (t + τ), D r ω ∂nnvolume) (I₁ φ (t + τ) ω - I₁ φ t ω)
          (I₂ φ (t + τ) ω - I₂ φ t ω) 0
      exact h4.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hD_int le_rfl) le_rfl)
        (zero_le (a := _)))
    have ha_g : Measurable (fun ω ↦ (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p) :=
      measurable_lintegral_Ioc_ω hS_g_joint x
    have ha_κ : Measurable (fun ω ↦ (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p) :=
      measurable_lintegral_Ioc_ω hS_κ_joint x
    have ha_f : Measurable (fun ω ↦ (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p) :=
      measurable_lintegral_Ioc_ω hS_f_joint x
    have hA_m : Measurable (fun ω ↦ (4 : ℝ≥0∞) ^ p *
        ((∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p +
         (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p +
         (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p)) :=
      ((ha_g.add ha_κ).add ha_f).const_mul ((4 : ℝ≥0∞) ^ p)
    have hI₁_m : Measurable (fun ω ↦ ‖I₁ φ (t + τ) ω - I₁ φ t ω‖ₑ ^ p) :=
      (((hI₁.2.2.1 (t + τ) htτ_le_T).1.mono (ℱ.le (t + τ))).sub
        ((hI₁.2.2.1 t ht_le_T).1.mono (ℱ.le t))).measurable.eNorm.pow_const p
    have hstoch_ω : ∀ {β' : ℕ → ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 → Ω → ℕ → E → ℝ}
        {σ' : ℕ → ℝ≥0 × Ω × E → ℝ} {I' : ℝ≥0 → Ω → ℝ},
        IsCylindricalWienerIntegral ℱ P T β' (fun r ω k ↦ ∫ y, σ r ω k y * φ y) I' →
        (∀ r ≤ T, ∀ ω k, LocallyIntegrable (σ r ω k) volume) →
        (∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ k : ℕ, ∀ᵐ z : E ∂volume,
          besselPotentialOp (1 - s) (σ r ω k) z = σ' k (r, ω, z)) →
        (∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
          ∀ᵐ z : E ∂volume, ∀ k : ℕ,
            Integrable (fun y ↦ besselKernel (1 - s) (z - y) * σ r ω k y) volume) →
        (∫⁻ ω, ‖I' (t + τ) ω - I' t ω‖ₑ ^ p ∂P) ≤
          C_bdg * ∫⁻ ω, (∫⁻ r in Ioc t (t + τ),
            (∑' k : ℕ, (∫⁻ z : E, ‖K_1 (x - z)‖ₑ * ‖σ' k (r, ω, z)‖ₑ ∂volume) ^ (2 : ℝ))
            ∂nnvolume) ^ (p / 2) ∂P := by
      intro β' σ σ' I' hI' hloc hσ'_ae hσ_pot
      refine (lintegral_enorm_sub_rpow_le_bdg hI' le_self_add htτ_le_T hp0).trans ?_
      refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (zero_le (a := _))
      filter_upwards [hσ'_ae, hσ_pot] with ω hω_eq hω_pot
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (half_pos hp0).le
      filter_upwards [ae_restrict_of_ae hω_eq,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioc hω_pot,
        ae_restrict_mem measurableSet_Ioc] with r hr_eq hr_pot hr_mem
      have hrT : r ≤ T := hr_mem.2.trans htτ_le_T
      refine tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow ?_ zero_le_two
      have heq_k : ∫ y : E, σ r ω k y * φ y = ∫ z : E, K_1 (x - z) * σ' k (r, ω, z) := by
        rw [KrylovBessel.pairing_besselPotential_scalar h1s_pos h1s_lt2 (hφ_cd.of_le (by simp))
          hφ_supp (hloc r hrT ω k) (hr_pot.mono fun z hz ↦ hz k)]
        refine integral_congr_ae ((hr_eq k).mono fun z hz ↦ ?_)
        have hφ_eq' : φ = fun y ↦ KrylovBessel.mollifier E ε (x - y) :=
          funext (KrylovBessel.mollifierTest_apply E ε x)
        dsimp only [K_1]
        rw [hφ_eq', KrylovBessel.besselInvTest_translate (KrylovBessel.mollifier_neg E ε) x z, hz]
      rw [heq_k]
      exact (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono fun z ↦ by rw [eNorm_mul])
    have hB₁ := hstoch_ω hI₁ hloc_σ₁ hσ₁'_ae
      (hpot_ae.mono fun ω hω ↦ hω.mono fun r hr ↦ hr.mono fun z hz ↦ hz.2.2.1)
    have hB₂ := hstoch_ω hI₂ hloc_σ₂ hσ₂'_ae
      (hpot_ae.mono fun ω hω ↦ hω.mono fun r hr ↦ hr.mono fun z hz ↦ hz.2.2.2)
    calc ∫⁻ ω, ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂P
        ≤ ∫⁻ ω, (4 : ℝ≥0∞) ^ p *
            ((4 : ℝ≥0∞) ^ p *
                ((∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p +
                 (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p +
                 (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p) +
              ‖I₁ φ (t + τ) ω - I₁ φ t ω‖ₑ ^ p +
              ‖I₂ φ (t + τ) ω - I₂ φ t ω‖ₑ ^ p) ∂P := lintegral_mono_ae hpt_ae
      _ = (4 : ℝ≥0∞) ^ p *
            ((4 : ℝ≥0∞) ^ p *
                ((∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p ∂P)) +
              (∫⁻ ω, ‖I₁ φ (t + τ) ω - I₁ φ t ω‖ₑ ^ p ∂P) +
              (∫⁻ ω, ‖I₂ φ (t + τ) ω - I₂ φ t ω‖ₑ ^ p ∂P)) := by
          rw [lintegral_const_mul' _ _ h4p_ne, lintegral_add_three hA_m hI₁_m,
            lintegral_const_mul' _ _ h4p_ne, lintegral_add_three ha_g ha_κ]
      _ ≤ (4 : ℝ≥0∞) ^ p *
            ((4 : ℝ≥0∞) ^ p *
                ((∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p ∂P)) +
              C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_1 r ω x ∂nnvolume) ^ (p / 2) ∂P) +
              C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_2 r ω x ∂nnvolume) ^ (p / 2) ∂P)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hB₁) hB₂) (zero_le (a := _))
  have hK_Δ_l1 : ∫⁻ u : E, ‖K_Δ u‖ₑ ∂volume ≤ ENNReal.ofReal (C_Δ * ε ^ (s - 2)) := by
    have hint : Integrable K_Δ volume := by
      dsimp only [K_Δ]
      rw [besselPotentialOp_eq_convolution]
      exact (integrable_besselKernel hs₀).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (((KrylovBessel.contDiff_mollifier E ε).of_le
          (by simp)).continuous_laplacian.integrable_of_hasCompactSupport
          (KrylovBessel.hasCompactSupport_mollifier E hε0).laplacian)
    have heq : ∫⁻ u : E, ‖K_Δ u‖ₑ ∂volume = ENNReal.ofReal (∫ u : E, |K_Δ u|) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun _ ↦ abs_nonneg _)).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hC_Δ ε hε0)
  have hK_2_l1 : ∫⁻ u : E, ‖K_2 u‖ₑ ∂volume ≤ ENNReal.ofReal (C_2 * ε ^ (s - 2)) := by
    have hint : Integrable K_2 volume :=
      KrylovBessel.integrable_besselInvTest h2s_lt2
        ((KrylovBessel.contDiff_mollifier E ε).of_le (by simp))
        (KrylovBessel.hasCompactSupport_mollifier E hε0)
    have heq : ∫⁻ u : E, ‖K_2 u‖ₑ ∂volume = ENNReal.ofReal (∫ u : E, |K_2 u|) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun _ ↦ abs_nonneg _)).symm
    rw [heq, show s - 2 = -(2 - s) by ring]
    exact ENNReal.ofReal_le_ofReal (hC_2 ε hε_mem)
  have hK_1_l1 : ∫⁻ u : E, ‖K_1 u‖ₑ ∂volume ≤ ENNReal.ofReal (C_1 * ε ^ (s - 1)) := by
    have hint : Integrable K_1 volume :=
      KrylovBessel.integrable_besselInvTest h1s_lt2
        ((KrylovBessel.contDiff_mollifier E ε).of_le (by simp))
        (KrylovBessel.hasCompactSupport_mollifier E hε0)
    have heq : ∫⁻ u : E, ‖K_1 u‖ₑ ∂volume = ENNReal.ofReal (∫ u : E, |K_1 u|) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun _ ↦ abs_nonneg _)).symm
    rw [heq, show s - 1 = -(1 - s) by ring]
    exact ENNReal.ofReal_le_ofReal (hC_1 ε hε_mem)
  have hscale_drift : ∀ {C : ℝ}, 0 ≤ C → ∀ {K : E → ℝ},
      (∫⁻ u : E, ‖K u‖ₑ ∂volume) ≤ ENNReal.ofReal (C * ε ^ (s - 2)) →
      (τ : ℝ≥0∞) ^ p * (∫⁻ u : E, ‖K u‖ₑ ∂volume) ^ p ≤
        (ENNReal.ofReal C) ^ p * (ENNReal.ofReal ε) ^ (p * s) := by
    intro C hC0 K hK
    have hK' : (∫⁻ u : E, ‖K u‖ₑ ∂volume) ^ p ≤
        (ENNReal.ofReal C) ^ p * (ENNReal.ofReal ε) ^ ((s - 2) * p) := by
      calc (∫⁻ u : E, ‖K u‖ₑ ∂volume) ^ p
          ≤ (ENNReal.ofReal (C * ε ^ (s - 2))) ^ p := ENNReal.rpow_le_rpow hK hp0.le
        _ = (ENNReal.ofReal C * (ENNReal.ofReal ε) ^ (s - 2)) ^ p := by
            rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_rpow_of_pos hε0]
        _ = (ENNReal.ofReal C) ^ p * ((ENNReal.ofReal ε) ^ (s - 2)) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ = (ENNReal.ofReal C) ^ p * (ENNReal.ofReal ε) ^ ((s - 2) * p) := by
            rw [← ENNReal.rpow_mul]
    calc (τ : ℝ≥0∞) ^ p * (∫⁻ u : E, ‖K u‖ₑ ∂volume) ^ p
        ≤ (ENNReal.ofReal ε) ^ (2 * p) *
            ((ENNReal.ofReal C) ^ p * (ENNReal.ofReal ε) ^ ((s - 2) * p)) := by
          rw [hτ_eq_ε2, ← ENNReal.rpow_mul]
          exact mul_le_mul_of_nonneg_left hK' (zero_le (a := _))
      _ = (ENNReal.ofReal C) ^ p *
            ((ENNReal.ofReal ε) ^ (2 * p) * (ENNReal.ofReal ε) ^ ((s - 2) * p)) := by ring
      _ = (ENNReal.ofReal C) ^ p * (ENNReal.ofReal ε) ^ (p * s) := by
          rw [← ENNReal.rpow_add (2 * p) ((s - 2) * p) (ENNReal.ofReal_pos.mpr hε0).ne'
            ENNReal.ofReal_ne_top]
          congr 2; ring
  have hscale_stoch : (τ : ℝ≥0∞) ^ (p / 2) * (∫⁻ u : E, ‖K_1 u‖ₑ ∂volume) ^ p ≤
      (ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ (p * s) := by
    have hK' : (∫⁻ u : E, ‖K_1 u‖ₑ ∂volume) ^ p ≤
        (ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ ((s - 1) * p) := by
      calc (∫⁻ u : E, ‖K_1 u‖ₑ ∂volume) ^ p
          ≤ (ENNReal.ofReal (C_1 * ε ^ (s - 1))) ^ p := ENNReal.rpow_le_rpow hK_1_l1 hp0.le
        _ = (ENNReal.ofReal C_1 * (ENNReal.ofReal ε) ^ (s - 1)) ^ p := by
            rw [ENNReal.ofReal_mul hC_10, ENNReal.ofReal_rpow_of_pos hε0]
        _ = (ENNReal.ofReal C_1) ^ p * ((ENNReal.ofReal ε) ^ (s - 1)) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ = (ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ ((s - 1) * p) := by
            rw [← ENNReal.rpow_mul]
    calc (τ : ℝ≥0∞) ^ (p / 2) * (∫⁻ u : E, ‖K_1 u‖ₑ ∂volume) ^ p
        ≤ (ENNReal.ofReal ε) ^ p *
            ((ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ ((s - 1) * p)) := by
          rw [hτ_eq_ε2, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
          exact mul_le_mul_of_nonneg_left hK' (zero_le (a := _))
      _ = (ENNReal.ofReal C_1) ^ p *
            ((ENNReal.ofReal ε) ^ p * (ENNReal.ofReal ε) ^ ((s - 1) * p)) := by ring
      _ = (ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ (p * s) := by
          rw [← ENNReal.rpow_add p ((s - 1) * p) (ENNReal.ofReal_pos.mpr hε0).ne'
            ENNReal.ofReal_ne_top]
          congr 2; ring
  have hT_g := (lintegral_drift_conv_rpow_le (P := P) hτT hp1 hK_Δ_m hg'_sm.measurable).trans
    (mul_le_mul_of_nonneg_right (hscale_drift hC_Δ0 hK_Δ_l1) (zero_le (a := _)))
  have hT_κ := (lintegral_drift_conv_rpow_le (P := P) hτT hp1 hK_2_m hκ'_sm.measurable).trans
    (mul_le_mul_of_nonneg_right (hscale_drift hC_20 hK_2_l1) (zero_le (a := _)))
  have hT_f := (lintegral_drift_conv_rpow_le (P := P) hτT hp1 hK_2_m hf'_sm.measurable).trans
    (mul_le_mul_of_nonneg_right (hscale_drift hC_20 hK_2_l1) (zero_le (a := _)))
  have hT_σ₁ := (lintegral_stoch_conv_rpow_le (P := P) hτT hp hK_1_m fun k ↦
    (hσ₁'_sm k).measurable).trans
      (mul_le_mul_of_nonneg_right hscale_stoch (zero_le (a := _)))
  have hT_σ₂ := (lintegral_stoch_conv_rpow_le (P := P) hτT hp hK_1_m fun k ↦
    (hσ₂'_sm k).measurable).trans
      (mul_le_mul_of_nonneg_right hscale_stoch (zero_le (a := _)))
  have hlin : ∀ {F₁ F₂ F₃ F₄ F₅ : ℝ≥0 → E → ℝ≥0∞},
      Measurable (Function.uncurry F₁) → Measurable (Function.uncurry F₂) →
      Measurable (Function.uncurry F₃) → Measurable (Function.uncurry F₄) →
      (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
        ((4 : ℝ≥0∞) ^ p * (F₁ t x + F₂ t x + F₃ t x) + C_bdg * F₄ t x + C_bdg * F₅ t x)
        ∂volume ∂nnvolume) =
      (4 : ℝ≥0∞) ^ p *
        ((∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, F₁ t x ∂volume ∂nnvolume) +
         (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, F₂ t x ∂volume ∂nnvolume) +
         (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, F₃ t x ∂volume ∂nnvolume)) +
        C_bdg * (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, F₄ t x ∂volume ∂nnvolume) +
        C_bdg * (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, F₅ t x ∂volume ∂nnvolume) := by
    intro F₁ F₂ F₃ F₄ F₅ hF₁ hF₂ hF₃ hF₄
    have h1 : ∀ t, (∫⁻ x : E, ((4 : ℝ≥0∞) ^ p * (F₁ t x + F₂ t x + F₃ t x) +
        C_bdg * F₄ t x + C_bdg * F₅ t x) ∂volume) =
        (4 : ℝ≥0∞) ^ p * ((∫⁻ x : E, F₁ t x ∂volume) + (∫⁻ x : E, F₂ t x ∂volume) +
          (∫⁻ x : E, F₃ t x ∂volume)) +
        C_bdg * (∫⁻ x : E, F₄ t x ∂volume) + C_bdg * (∫⁻ x : E, F₅ t x ∂volume) := fun t ↦ by
      have m₁ : Measurable (F₁ t) := hF₁.comp ((measurable_const (a := t)).prodMk measurable_id)
      have m₂ : Measurable (F₂ t) := hF₂.comp ((measurable_const (a := t)).prodMk measurable_id)
      have m₃ : Measurable (F₃ t) := hF₃.comp ((measurable_const (a := t)).prodMk measurable_id)
      have m₄ : Measurable (F₄ t) := hF₄.comp ((measurable_const (a := t)).prodMk measurable_id)
      have mA : Measurable (fun x ↦ (4 : ℝ≥0∞) ^ p * (F₁ t x + F₂ t x + F₃ t x)) :=
        ((m₁.add m₂).add m₃).const_mul ((4 : ℝ≥0∞) ^ p)
      have m4c : Measurable (fun x ↦ C_bdg * F₄ t x) := m₄.const_mul C_bdg
      rw [lintegral_add_three mA m4c, lintegral_const_mul' _ _ h4p_ne,
        lintegral_const_mul' _ _ hbdg_ne, lintegral_const_mul' _ _ hbdg_ne,
        lintegral_add_three m₁ m₂]
    simp_rw [h1]
    have t₁ : Measurable (fun t ↦ ∫⁻ x : E, F₁ t x ∂volume) := hF₁.lintegral_prod_right'
    have t₂ : Measurable (fun t ↦ ∫⁻ x : E, F₂ t x ∂volume) := hF₂.lintegral_prod_right'
    have t₃ : Measurable (fun t ↦ ∫⁻ x : E, F₃ t x ∂volume) := hF₃.lintegral_prod_right'
    have t₄ : Measurable (fun t ↦ ∫⁻ x : E, F₄ t x ∂volume) := hF₄.lintegral_prod_right'
    have tA : Measurable (fun t ↦ (4 : ℝ≥0∞) ^ p * ((∫⁻ x : E, F₁ t x ∂volume) +
        (∫⁻ x : E, F₂ t x ∂volume) + (∫⁻ x : E, F₃ t x ∂volume))) :=
      ((t₁.add t₂).add t₃).const_mul ((4 : ℝ≥0∞) ^ p)
    have t4c : Measurable (fun t ↦ C_bdg * ∫⁻ x : E, F₄ t x ∂volume) := t₄.const_mul C_bdg
    rw [lintegral_add_three tA t4c, lintegral_const_mul' _ _ h4p_ne,
      lintegral_const_mul' _ _ hbdg_ne, lintegral_const_mul' _ _ hbdg_ne,
      lintegral_add_three t₁ t₂]
  calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
        ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂P ∂volume ∂nnvolume
      ≤ ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          (4 : ℝ≥0∞) ^ p *
            ((4 : ℝ≥0∞) ^ p *
                ((∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p ∂P)) +
              C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_1 r ω x ∂nnvolume) ^ (p / 2) ∂P) +
              C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_2 r ω x ∂nnvolume) ^ (p / 2) ∂P))
          ∂volume ∂nnvolume :=
        setLIntegral_mono' measurableSet_Ioc fun t ht ↦ lintegral_mono fun x ↦ htx_bound t ht x
    _ = (4 : ℝ≥0∞) ^ p *
          ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
            ((4 : ℝ≥0∞) ^ p *
                ((∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p ∂P) +
                 (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p ∂P)) +
              C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_1 r ω x ∂nnvolume) ^ (p / 2) ∂P) +
              C_bdg * (∫⁻ ω, (∫⁻ r in Ioc t (t + τ), H_2 r ω x ∂nnvolume) ^ (p / 2) ∂P))
          ∂volume ∂nnvolume := by
        simp_rw [lintegral_const_mul' _ _ h4p_ne]
    _ = (4 : ℝ≥0∞) ^ p *
          ((4 : ℝ≥0∞) ^ p *
              ((∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
                  (∫⁻ r in Ioc t (t + τ), S_g r ω x ∂nnvolume) ^ p ∂P ∂volume ∂nnvolume) +
               (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
                  (∫⁻ r in Ioc t (t + τ), S_κ r ω x ∂nnvolume) ^ p ∂P ∂volume ∂nnvolume) +
               (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
                  (∫⁻ r in Ioc t (t + τ), S_f r ω x ∂nnvolume) ^ p ∂P ∂volume ∂nnvolume)) +
            C_bdg * (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
                (∫⁻ r in Ioc t (t + τ), H_1 r ω x ∂nnvolume) ^ (p / 2) ∂P ∂volume ∂nnvolume) +
            C_bdg * (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
                (∫⁻ r in Ioc t (t + τ), H_2 r ω x ∂nnvolume) ^ (p / 2) ∂P ∂volume ∂nnvolume)) := by
        congr 1
        exact hlin (measurable_lintegral_Ioc_rpow hS_g_joint)
          (measurable_lintegral_Ioc_rpow hS_κ_joint)
          (measurable_lintegral_Ioc_rpow hS_f_joint)
          (measurable_lintegral_Ioc_rpow hH_1_joint)
    _ ≤ (4 : ℝ≥0∞) ^ p *
          ((4 : ℝ≥0∞) ^ p *
              (((ENNReal.ofReal C_Δ) ^ p * (ENNReal.ofReal ε) ^ (p * s) * M_g) +
               ((ENNReal.ofReal C_2) ^ p * (ENNReal.ofReal ε) ^ (p * s) * M_κ) +
               ((ENNReal.ofReal C_2) ^ p * (ENNReal.ofReal ε) ^ (p * s) * M_f)) +
            C_bdg * ((ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ (p * s) * M_σ₁) +
            C_bdg * ((ENNReal.ofReal C_1) ^ p * (ENNReal.ofReal ε) ^ (p * s) * M_σ₂)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT_g hT_κ) hT_f)
                (zero_le (a := _)))
              (mul_le_mul_of_nonneg_left hT_σ₁ (zero_le (a := _))))
            (mul_le_mul_of_nonneg_left hT_σ₂ (zero_le (a := _))))
          (zero_le (a := _))
    _ = C_t * (ENNReal.ofReal ε) ^ (p * s) := by dsimp only [C_t]; ring

end TemporalModulus

/-! ### Final assembly of Krylov's parabolic Sobolev–Hölder embedding -/

section FinalAssembly

/-- **Complete proof under standard Lean axioms of Krylov's parabolic Sobolev–Hölder embedding**:
combines the
spatial Bessel-lift modulus, radial mollification error, temporal weak-SPDE modulus, and
stochastic parabolic Morrey–Slobodeckij finiteness across every dimension `d : ℕ`. -/
theorem krylov_parabolic_sobolev_holder_proof
    (d : ℕ) {p s : ℝ} {T α : ℝ≥0}
    (hp : 2 ≤ p) (hs₀ : 0 < s) (hs₁ : s < 1) (hT : 0 < T)
    (hα₀ : (0 : ℝ) < α)
    (hcrit : 3 * (α : ℝ) < s - ((d : ℝ) + 2) / p)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P]
    {β w : ℕ → ℝ≥0 → Ω → ℝ}
    {κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    {v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_sm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2.1 q.2.2))
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
        IsCylindricalWienerIntegral ℱ P T β (fun r ω k ↦ ∫ x, σ₁ r ω k x * φ x) (I₁ φ) ∧
        IsCylindricalWienerIntegral ℱ P T w (fun r ω k ↦ ∫ x, σ₂ r ω k x * φ x) (I₂ φ) ∧
        (∀ r ≤ T, ∀ ω,
          (∀ k : ℕ, Integrable (fun x ↦ σ₁ r ω k x * φ x) volume ∧
            Integrable (fun x ↦ σ₂ r ω k x * φ x) volume) ∧
          Integrable (fun x ↦ v r ω x * φ x) volume ∧
          Integrable (fun x ↦ v r ω x * Δ φ x) volume ∧
          Integrable (fun x ↦ κ r ω x * φ x) volume ∧
          Integrable (fun x ↦ fderiv ℝ φ x (f r ω x)) volume) ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P,
          IntegrableOn (fun r ↦ (∫ x, v r ω x * Δ φ x) +
            (∫ x, κ r ω x * φ x) - (∫ x, fderiv ℝ φ x (f r ω x)))
            (Ioc (0 : ℝ≥0) t) nnvolume ∧
          (∫ x, v t ω x * φ x) =
            (∫ r in Ioc (0 : ℝ≥0) t, ((∫ x, v r ω x * Δ φ x) +
              (∫ x, κ r ω x * φ x) - (∫ x, fderiv ℝ φ x (f r ω x))) ∂nnvolume) +
              I₁ φ t ω + I₂ φ t ω)
    (hg_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hg_meas : ∀ t ω, AEStronglyMeasurable (g t ω) volume)
    (hg_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hvg : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = besselPotentialOp s (g t ω) x)
    (hκ_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselPotentialOp (2 - s) (κ q.1 q.2.1) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hκ_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖besselPotentialOp (2 - s) (κ t ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hf_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselGradPotentialOp (2 - s) (f q.1 q.2.1) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hf_meas : ∀ t ω, AEStronglyMeasurable (besselGradPotentialOp (2 - s) (f t ω)) volume)
    (hf_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖besselGradPotentialOp (2 - s) (f t ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hσ₁_joint : ∀ k : ℕ, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselPotentialOp (1 - s) (σ₁ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hσ₁_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖besselPotentialOp (1 - s) (σ₁ t ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P) < ⊤)
    (hσ₂_joint : ∀ k : ℕ, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
        besselPotentialOp (1 - s) (σ₂ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hσ₂_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖besselPotentialOp (1 - s) (σ₂ t ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P) < ⊤)
    (hpot_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ besselKernel (2 - s) (x - y) * κ r ω y) volume ∧
        Integrable (fun y ↦ fderiv ℝ (besselKernel (2 - s)) (x - y) (f r ω y)) volume ∧
        (∀ k : ℕ, Integrable (fun y ↦ besselKernel (1 - s) (x - y) * σ₁ r ω k y) volume) ∧
        (∀ k : ℕ, Integrable (fun y ↦ besselKernel (1 - s) (x - y) * σ₂ r ω k y) volume))
    (hv_cont : ∀ᵐ ω ∂P, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ v z.1 ω z.2)) :
    ∀ᵐ ω ∂P,
      (∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |v z.1 ω z.2| ≤ M) ∧
      (∃ L : ℝ, ∀ z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d), z₁.1 ≤ T → z₂.1 ≤ T →
        |v z₁.1 ω z₁.2 - v z₂.1 ω z₂.2| ≤ L * (dist z₁.1 z₂.1 + dist z₁.2 z₂.2) ^ (α : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hv_Lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖v t ω x‖ₑ ^ p
      ∂volume ∂nnvolume ∂P) < ⊤ := by
    refine (lintegral_mono_ae
      (hvg.mono fun ω hω ↦ lintegral_mono_ae (hω.mono fun t ht ↦ ?_))).trans_lt hg_lp
    rw [lintegral_congr_ae (ht.mono fun x hx ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ ^ p) hx)]
    exact lintegral_enorm_besselPotentialOp_rpow_le hs₀ hp1 (hg_meas t ω)
  obtain ⟨C_x, hC_x_ne, hspatial⟩ :=
    spatial_modulus_of_besselPotentialLift hp1 hs₀ hs₁ hg_joint hg_lp hvg
  obtain ⟨C_t, hC_t_ne, htemporal⟩ :=
    temporal_modulus_of_mollified_spde hp hs₀ hs₁ hv_sm hweak hg_joint hg_meas hg_lp hvg
      hκ_joint hκ_lp hf_joint hf_meas hf_lp hσ₁_joint hσ₁_lp hσ₂_joint hσ₂_lp hpot_ae
  have hv_moll_int : ∀ ε > 0, ∀ r ≤ T, ∀ ω (x : E),
      Integrable (fun y ↦ v r ω y * KrylovBessel.mollifierTest E ε x y) volume :=
    fun ε hε r hr ω x ↦
      ((hweak (KrylovBessel.mollifierTest E ε x)
        ⟨KrylovBessel.contDiff_mollifierTest E ε x,
         KrylovBessel.hasCompactSupport_mollifierTest E hε x⟩).2.2.1 r hr ω).2.1
  have hmod : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ τ ∈ Ioc (0 : ℝ≥0) (min 1 T), ∀ h ∈ closedBall (0 : E) 1,
        (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          ‖v (t + τ) ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
        C * (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (p * s) := by
    have h4p_ne : (4 : ℝ≥0∞) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top
    let C : ℝ≥0∞ := (4 : ℝ≥0∞) ^ p * (C_x + C_x + C_t + C_x)
    have hC_ne : C ≠ ⊤ := ENNReal.mul_ne_top h4p_ne
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hC_x_ne, hC_x_ne⟩, hC_t_ne⟩, hC_x_ne⟩)
    refine ⟨C, hC_ne, fun τ hτ h _ ↦ ?_⟩
    have hτT : τ ≤ T := hτ.2.trans (min_le_right 1 T)
    let ε : ℝ := Real.sqrt (τ : ℝ)
    have hε0 : 0 < ε := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hτ.1)
    let vM : ℝ≥0 → Ω → E → ℝ := fun t ω x ↦
      ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y
    have hvM_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω × E ↦ vM q.1 q.2.1 q.2.2) := by
      have hprod : StronglyMeasurable (fun q : (ℝ≥0 × Ω × E) × E ↦
          v q.1.1 q.1.2.1 q.2 * KrylovBessel.mollifier E ε (q.1.2.2 - q.2)) :=
        (hv_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd))).mul
          (((KrylovBessel.contDiff_mollifier E ε).continuous.measurable.comp
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub
              measurable_snd)).stronglyMeasurable)
      exact hprod.integral_prod_right'
    have hpt : ∀ ω t (x : E),
        ‖v (t + τ) ω (x + h) - v t ω x‖ₑ ^ p ≤ (4 : ℝ≥0∞) ^ p *
          (‖v (t + τ) ω (x + h) - v (t + τ) ω x‖ₑ ^ p +
           ‖v (t + τ) ω x - vM (t + τ) ω x‖ₑ ^ p +
           ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p +
           ‖v t ω x - vM t ω x‖ₑ ^ p) := fun ω t x ↦ by
      have hsplit : v (t + τ) ω (x + h) - v t ω x =
          (v (t + τ) ω (x + h) - v (t + τ) ω x) +
          (v (t + τ) ω x - vM (t + τ) ω x) +
          (vM (t + τ) ω x - vM t ω x) +
          (vM t ω x - v t ω x) := by ring
      rw [hsplit]
      have h4 := enorm_add_four_rpow_le hp0.le (v (t + τ) ω (x + h) - v (t + τ) ω x)
        (v (t + τ) ω x - vM (t + τ) ω x) (vM (t + τ) ω x - vM t ω x) (vM t ω x - v t ω x)
      rwa [eNorm_sub_rev (vM t ω x) (v t ω x)] at h4
    have hT1 : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          ‖v (t + τ) ω (x + h) - v (t + τ) ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
        C_x * (ENNReal.ofReal ‖h‖) ^ (p * s) := by
      refine (lintegral_mono fun ω ↦ ?_).trans (hspatial h)
      have hmF : Measurable (fun u : ℝ≥0 ↦ ∫⁻ x : E, ‖v u ω (x + h) - v u ω x‖ₑ ^ p ∂volume) :=
        (((hv_sm.measurable.comp (measurable_fst.prodMk
          ((measurable_const (a := ω)).prodMk (measurable_snd.add measurable_const)))).sub
          (hv_sm.measurable.comp (measurable_fst.prodMk
            ((measurable_const (a := ω)).prodMk
              measurable_snd)))).eNorm.pow_const p).lintegral_prod_right'
      exact setLIntegral_add_right_Ioc_le hτT hmF
    have hT2 : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          ‖v (t + τ) ω x - vM (t + τ) ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
        C_x * (ENNReal.ofReal ε) ^ (p * s) := by
      refine (lintegral_mono fun ω ↦ ?_).trans
        (mollification_error_of_spatial_modulus hp1 hs₀ hv_sm hv_moll_int hspatial hε0)
      have hmF : Measurable (fun u : ℝ≥0 ↦ ∫⁻ x : E, ‖v u ω x - vM u ω x‖ₑ ^ p ∂volume) :=
        (((hv_sm.measurable.comp (measurable_fst.prodMk
          ((measurable_const (a := ω)).prodMk measurable_snd))).sub
          (hvM_sm.measurable.comp (measurable_fst.prodMk
            ((measurable_const (a := ω)).prodMk
              measurable_snd)))).eNorm.pow_const p).lintegral_prod_right'
      exact setLIntegral_add_right_Ioc_le hτT hmF
    have hT3 : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
        C_t * (ENNReal.ofReal ε) ^ (p * s) := htemporal τ hτ
    have hT4 : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          ‖v t ω x - vM t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
        C_x * (ENNReal.ofReal ε) ^ (p * s) := by
      refine (lintegral_mono fun ω ↦ lintegral_mono_set (Ioc_subset_Ioc_right tsub_le_self)).trans
        (mollification_error_of_spatial_modulus hp1 hs₀ hv_sm hv_moll_int hspatial hε0)
    have hpow_h : (ENNReal.ofReal ‖h‖) ^ (p * s) ≤
        (ENNReal.ofReal (ε + ‖h‖)) ^ (p * s) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hε0.le))
        (mul_pos hp0 hs₀).le
    have hpow_ε : (ENNReal.ofReal ε) ^ (p * s) ≤
        (ENNReal.ofReal (ε + ‖h‖)) ^ (p * s) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg h)))
        (mul_pos hp0 hs₀).le
    have hadd4 : ∀ {A₁ A₂ A₃ A₄ : Ω → ℝ≥0 → E → ℝ≥0∞},
        Measurable (fun q : (Ω × ℝ≥0) × E ↦ A₁ q.1.1 q.1.2 q.2) →
        Measurable (fun q : (Ω × ℝ≥0) × E ↦ A₂ q.1.1 q.1.2 q.2) →
        Measurable (fun q : (Ω × ℝ≥0) × E ↦ A₃ q.1.1 q.1.2 q.2) →
        (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          (A₁ ω t x + A₂ ω t x + A₃ ω t x + A₄ ω t x) ∂volume ∂nnvolume ∂P) =
        (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₁ ω t x ∂volume ∂nnvolume ∂P) +
        (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₂ ω t x ∂volume ∂nnvolume ∂P) +
        (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₃ ω t x ∂volume ∂nnvolume ∂P) +
        (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₄ ω t x ∂volume ∂nnvolume ∂P) := by
      intro A₁ A₂ A₃ A₄ hA₁ hA₂ hA₃
      have h1 : ∀ ω t, (∫⁻ x : E, (A₁ ω t x + A₂ ω t x + A₃ ω t x + A₄ ω t x) ∂volume) =
          (∫⁻ x : E, A₁ ω t x ∂volume) + (∫⁻ x : E, A₂ ω t x ∂volume) +
          (∫⁻ x : E, A₃ ω t x ∂volume) + (∫⁻ x : E, A₄ ω t x ∂volume) := fun ω t ↦ by
        have m₁ : Measurable (A₁ ω t) :=
          hA₁.comp ((measurable_const (a := (ω, t))).prodMk measurable_id)
        have m₂ : Measurable (A₂ ω t) :=
          hA₂.comp ((measurable_const (a := (ω, t))).prodMk measurable_id)
        have m₃ : Measurable (A₃ ω t) :=
          hA₃.comp ((measurable_const (a := (ω, t))).prodMk measurable_id)
        exact lintegral_add_four m₁ m₂ m₃
      simp_rw [h1]
      have t₁ : Measurable (fun q : Ω × ℝ≥0 ↦ ∫⁻ x : E, A₁ q.1 q.2 x ∂volume) :=
        hA₁.lintegral_prod_right'
      have t₂ : Measurable (fun q : Ω × ℝ≥0 ↦ ∫⁻ x : E, A₂ q.1 q.2 x ∂volume) :=
        hA₂.lintegral_prod_right'
      have t₃ : Measurable (fun q : Ω × ℝ≥0 ↦ ∫⁻ x : E, A₃ q.1 q.2 x ∂volume) :=
        hA₃.lintegral_prod_right'
      have h2 : ∀ ω, (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ),
          ((∫⁻ x : E, A₁ ω t x ∂volume) + (∫⁻ x : E, A₂ ω t x ∂volume) +
           (∫⁻ x : E, A₃ ω t x ∂volume) + (∫⁻ x : E, A₄ ω t x ∂volume)) ∂nnvolume) =
          (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₁ ω t x ∂volume ∂nnvolume) +
          (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₂ ω t x ∂volume ∂nnvolume) +
          (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₃ ω t x ∂volume ∂nnvolume) +
          (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, A₄ ω t x ∂volume ∂nnvolume) := fun ω ↦ by
        have n₁ : Measurable (fun t ↦ ∫⁻ x : E, A₁ ω t x ∂volume) :=
          t₁.comp ((measurable_const (a := ω)).prodMk measurable_id)
        have n₂ : Measurable (fun t ↦ ∫⁻ x : E, A₂ ω t x ∂volume) :=
          t₂.comp ((measurable_const (a := ω)).prodMk measurable_id)
        have n₃ : Measurable (fun t ↦ ∫⁻ x : E, A₃ ω t x ∂volume) :=
          t₃.comp ((measurable_const (a := ω)).prodMk measurable_id)
        exact lintegral_add_four n₁ n₂ n₃
      simp_rw [h2]
      have w₁ : Measurable (fun ω ↦ ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ),
          ∫⁻ x : E, A₁ ω t x ∂volume ∂nnvolume) := t₁.lintegral_prod_right'
      have w₂ : Measurable (fun ω ↦ ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ),
          ∫⁻ x : E, A₂ ω t x ∂volume ∂nnvolume) := t₂.lintegral_prod_right'
      have w₃ : Measurable (fun ω ↦ ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ),
          ∫⁻ x : E, A₃ ω t x ∂volume ∂nnvolume) := t₃.lintegral_prod_right'
      exact lintegral_add_four w₁ w₂ w₃
    have hA₁_m : Measurable (fun q : (Ω × ℝ≥0) × E ↦
        ‖v (q.1.2 + τ) q.1.1 (q.2 + h) - v (q.1.2 + τ) q.1.1 q.2‖ₑ ^ p) :=
      (((hv_sm.measurable.comp
        (((measurable_snd.comp measurable_fst).add measurable_const).prodMk
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.add measurable_const)))).sub
        (hv_sm.measurable.comp
          (((measurable_snd.comp measurable_fst).add measurable_const).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).eNorm).pow_const p
    have hA₂_m : Measurable (fun q : (Ω × ℝ≥0) × E ↦
        ‖v (q.1.2 + τ) q.1.1 q.2 - vM (q.1.2 + τ) q.1.1 q.2‖ₑ ^ p) :=
      (((hv_sm.measurable.comp
        (((measurable_snd.comp measurable_fst).add measurable_const).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).sub
        (hvM_sm.measurable.comp
          (((measurable_snd.comp measurable_fst).add measurable_const).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).eNorm).pow_const p
    have hA₃_m : Measurable (fun q : (Ω × ℝ≥0) × E ↦
        ‖vM (q.1.2 + τ) q.1.1 q.2 - vM q.1.2 q.1.1 q.2‖ₑ ^ p) :=
      (((hvM_sm.measurable.comp
        (((measurable_snd.comp measurable_fst).add measurable_const).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).sub
        (hvM_sm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).eNorm).pow_const p
    calc ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
          ‖v (t + τ) ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P
        ≤ ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
            (4 : ℝ≥0∞) ^ p *
              (‖v (t + τ) ω (x + h) - v (t + τ) ω x‖ₑ ^ p +
               ‖v (t + τ) ω x - vM (t + τ) ω x‖ₑ ^ p +
               ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p +
               ‖v t ω x - vM t ω x‖ₑ ^ p) ∂volume ∂nnvolume ∂P :=
          lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc fun t _ ↦
            lintegral_mono fun x ↦ hpt ω t x
      _ = (4 : ℝ≥0∞) ^ p *
            ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
              (‖v (t + τ) ω (x + h) - v (t + τ) ω x‖ₑ ^ p +
               ‖v (t + τ) ω x - vM (t + τ) ω x‖ₑ ^ p +
               ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p +
               ‖v t ω x - vM t ω x‖ₑ ^ p) ∂volume ∂nnvolume ∂P := by
          simp_rw [lintegral_const_mul' _ _ h4p_ne]
      _ = (4 : ℝ≥0∞) ^ p *
            ((∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
                ‖v (t + τ) ω (x + h) - v (t + τ) ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
                ‖v (t + τ) ω x - vM (t + τ) ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
                ‖vM (t + τ) ω x - vM t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
                ‖v t ω x - vM t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P)) := by
          congr 1; exact hadd4 hA₁_m hA₂_m hA₃_m
      _ ≤ (4 : ℝ≥0∞) ^ p *
            (C_x * (ENNReal.ofReal (ε + ‖h‖)) ^ (p * s) +
             C_x * (ENNReal.ofReal (ε + ‖h‖)) ^ (p * s) +
             C_t * (ENNReal.ofReal (ε + ‖h‖)) ^ (p * s) +
             C_x * (ENNReal.ofReal (ε + ‖h‖)) ^ (p * s)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
            (zero_le (a := _))
          · exact hT1.trans (mul_le_mul_of_nonneg_left hpow_h (zero_le (a := _)))
          · exact hT2.trans (mul_le_mul_of_nonneg_left hpow_ε (zero_le (a := _)))
          · exact hT3.trans (mul_le_mul_of_nonneg_left hpow_ε (zero_le (a := _)))
          · exact hT4.trans (mul_le_mul_of_nonneg_left hpow_ε (zero_le (a := _)))
      _ = C * (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (p * s) := by
          dsimp only [C, ε]; ring
  exact ae_hasFiniteSpaceTimeHolder_of_parabolic_modulus d hp1 hT hα₀ hcrit hv_sm hv_Lp hmod hv_cont

end FinalAssembly

end ProbabilityTheory
