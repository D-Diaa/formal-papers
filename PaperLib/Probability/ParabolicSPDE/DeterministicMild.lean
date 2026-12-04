module

public import PaperLib.Probability.ParabolicSPDE.ParabolicHeatLimit
public import PaperLib.Probability.ParabolicSPDE.BesselResidual

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import PaperLib.Probability.ParabolicSPDE.StochasticConvol
import PaperLib.Probability.SPDE.StochasticPairing
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Deterministic Parabolic Mild Convolution in `L^p` and Exact Duality Pairing

Constructs the `L^p(Ω × (0, T] × ℝ^d)` limit `g = lim_{η ↓ 0} (P_T - L_{η, T}) H` of the
deterministic parabolic mild operator applied to a stopped forcing field
`H(ω, s, y) = 1_{(0, τ(ω)]}(s) h(s, ω, y)` (`p ≥ 2`, `0 < δ ≤ 1`), using the Young `L^p` bound for
`parabolicHeatOp`, the parabolic Calderón–Zygmund `L^p` and Cauchy bounds from
`ParabolicHeatLimit`, and exact Bessel–heat test-function duality.

## Main declarations

* `ProbabilityTheory.integral_Ioc_nnvolume_eq_volume`
* `ProbabilityTheory.exists_deterministicMild_lp_and_pairing`
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set Finset TauCeti PaperLib.Probability
open scoped NNReal ENNReal Convolution FourierTransform Laplacian

namespace ProbabilityTheory

section DeterministicMildHelpers

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Elementary Young-style `ℝ≥0∞` bound without conjugate exponents: for `1 ≤ p` and `b ≤ M`,
`a * b ≤ M * a ^ p + b`. -/
private lemma mul_le_mul_rpow_add_ennreal {p : ℝ} (hp : 1 ≤ p) {a b M : ℝ≥0∞} (hb : b ≤ M) :
    a * b ≤ M * a ^ p + b := by
  by_cases ha : a ≤ 1
  · calc a * b ≤ 1 * b := mul_le_mul_left ha b
      _ = b := one_mul b
      _ ≤ M * a ^ p + b := le_add_self
  · have h1a : 1 ≤ a := le_of_not_ge ha
    have hap : a ≤ a ^ p := by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h1a hp
    calc a * b ≤ a ^ p * M := mul_le_mul' hap hb
      _ = M * a ^ p := mul_comm _ _
      _ ≤ M * a ^ p + b := le_self_add

/-- Pushforward identity converting an `nnvolume` Bochner set integral on `Ioc a b` to Lebesgue
measure on `ℝ`. -/
theorem integral_Ioc_nnvolume_eq_volume {a b : ℝ≥0} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∫ r in Set.Ioc a b, f (r : ℝ) ∂nnvolume =
      ∫ s in Set.Ioc (a : ℝ) (b : ℝ), f s ∂volume := by
  have hsub : Set.Ioc (a : ℝ) (b : ℝ) ⊆ Set.Ici (0 : ℝ) :=
    fun _ hs => (NNReal.coe_nonneg a).trans hs.1.le
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  have hrew : (fun r : ℝ≥0 => (Set.Ioc a b).indicator (fun r => f (r : ℝ)) r) =
      fun r : ℝ≥0 => ((Set.Ioc (a : ℝ) (b : ℝ)).indicator f) (r : ℝ) := by
    ext r
    have hiff : r ∈ Set.Ioc a b ↔ (r : ℝ) ∈ Set.Ioc (a : ℝ) (b : ℝ) := by
      simp only [Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
    by_cases hr : r ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hiff.mp hr)]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hiff.mpr hr)]
  have hm : AEStronglyMeasurable ((Set.Ioc (a : ℝ) (b : ℝ)).indicator f)
      (Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume) := by
    rw [map_coe_nnvolume]
    exact (hf.indicator measurableSet_Ioc).mono_measure Measure.restrict_le_self
  rw [hrew, ← integral_map NNReal.continuous_coe.measurable.aemeasurable hm,
    map_coe_nnvolume, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
    integral_indicator measurableSet_Ioc]

/-- Semigroup associativity `K_u ⋆ (K_ε ⋆ g) = K_{u + ε} ⋆ g` for compactly supported continuous
functions. -/
private lemma heatKernel_conv_heatKernel_conv {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hgc : HasCompactSupport g) :
    heatKernel u ⋆ (heatKernel ε ⋆ g) = heatKernel (u + ε) ⋆ g := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hgc
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hgc
  have hM' : ∀ x : E, |g x| ≤ M := fun x => by simpa [Real.norm_eq_abs] using hM x
  have hKu := integrable_heatKernel (E := E) hu
  have hKε := integrable_heatKernel (E := E) hε
  have hKue := integrable_heatKernel (E := E) (add_pos hu hε)
  have hae : (heatKernel u ⋆ (heatKernel ε ⋆ g)) =ᵐ[volume] (heatKernel (u + ε) ⋆ g) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hKu (integrable_convolution_real hKε hg_int))
      (integrable_convolution_real hKue hg_int) fun ξ => ?_
    rw [fourier_convolution_real hKu (integrable_convolution_real hKε hg_int),
      fourier_convolution_real hKε hg_int, ← mul_assoc,
      ← fourier_convolution_real hKu hKε, heatKernel_convolution_heatKernel hu hε,
      fourier_convolution_real hKue hg_int]
  have hc1 := continuous_convolution_of_integrable_of_bdd_continuous hKu
    (continuous_convolution_of_integrable_of_bdd_continuous hKε hg_cont M hM') _
    (abs_convolution_le_of_bdd hKε hg_cont hM')
  have hc2 := continuous_convolution_of_integrable_of_bdd_continuous hKue hg_cont M hM'
  exact (hc1.ae_eq_iff_eq volume hc2).1 hae

/-- Laplacian-heat compatibility `Δ K_u ⋆ (K_ε ⋆ ψ) = K_{u + ε} ⋆ Δ ψ` for `ψ ∈ C_c²`. -/
private lemma laplacian_heatKernel_conv_heatKernel_conv {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ) :
    Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ (heatKernel ε ⋆ ψ) =
      heatKernel (u + ε) ⋆ Δ ψ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hcψ
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  have hM' : ∀ x : E, |ψ x| ≤ M := fun x => by simpa [Real.norm_eq_abs] using hM x
  have hΔK_int : Integrable (Δ (heatKernel u : E → ℝ)) volume :=
    integrable_laplacian_heatKernel hu
  have hcomm : Δ (heatKernel u : E → ℝ) ⋆ (heatKernel ε ⋆ ψ) =
      heatKernel ε ⋆ (Δ (heatKernel u : E → ℝ) ⋆ ψ) :=
    funext fun x => convolution_assoc_comm_real hΔK_int (integrable_heatKernel hε)
      hψ_int hψ.continuous hM' x
  have hlap : Δ (heatKernel u : E → ℝ) ⋆ ψ = heatKernel u ⋆ Δ ψ := by
    have h1 : Δ (heatKernel u ⋆ ψ) = heatKernel u ⋆ Δ ψ :=
      HasCompactSupport.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hcψ
        (integrable_heatKernel hu).locallyIntegrable hψ
    have h2 : Δ (heatKernel u ⋆ ψ) = Δ (heatKernel u : E → ℝ) ⋆ ψ :=
      funext fun x => laplacian_heatKernel_convolution hu hψ.continuous.aestronglyMeasurable
        (ae_of_all _ hM) x
    exact h2.symm.trans h1
  rw [hcomm, hlap, heatKernel_conv_heatKernel_conv hε hu hψ.continuous_laplacian hcψ.laplacian,
    add_comm ε u]

/-- `L¹` convolution norm bound `∫⁻ y, ‖(k ⋆ g) y‖ₑ ≤ (∫⁻ z, ‖k z‖ₑ) * (∫⁻ y, ‖g y‖ₑ)`. -/
private lemma lintegral_enorm_conv_le {k g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Integrable k volume) (hg : Integrable g volume) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(k ⋆ g) y‖ₑ ∂volume ≤
      (∫⁻ z : EuclideanSpace ℝ (Fin d), ‖k z‖ₑ ∂volume) *
        (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ∂volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let k' : E → ℝ := hk.aestronglyMeasurable.mk k
  let g' : E → ℝ := hg.aestronglyMeasurable.mk g
  have hprod : Measurable (fun p : E × E => ‖k' p.2‖ₑ * ‖g' (p.1 - p.2)‖ₑ) :=
    (hk.aestronglyMeasurable.measurable_mk.comp measurable_snd).eNorm.mul
      (hg.aestronglyMeasurable.measurable_mk.comp (measurable_fst.sub measurable_snd)).eNorm
  have hk_eq : (∫⁻ z : E, ‖k' z‖ₑ ∂volume) = ∫⁻ z : E, ‖k z‖ₑ ∂volume :=
    lintegral_congr_ae (hk.aestronglyMeasurable.ae_eq_mk.mono fun z hz => by
      dsimp only [k']; rw [← hz])
  have hg_eq : (∫⁻ y : E, ‖g' y‖ₑ ∂volume) = ∫⁻ y : E, ‖g y‖ₑ ∂volume :=
    lintegral_congr_ae (hg.aestronglyMeasurable.ae_eq_mk.mono fun y hy => by
      dsimp only [g']; rw [← hy])
  have hconv_eq (y : E) : (k ⋆ g) y = (k' ⋆ g') y := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hshift : ∀ᵐ z : E ∂volume, g (y - z) = g' (y - z) :=
      (Measure.measurePreserving_sub_left (volume : Measure E) y).quasiMeasurePreserving.ae
        hg.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hk.aestronglyMeasurable.ae_eq_mk, hshift] with z hz1 hz2
    rw [hz1, hz2]
  calc ∫⁻ y : E, ‖(k ⋆ g) y‖ₑ ∂volume
      = ∫⁻ y : E, ‖(k' ⋆ g') y‖ₑ ∂volume := lintegral_congr fun y => by rw [hconv_eq y]
    _ ≤ ∫⁻ y : E, ∫⁻ z : E, ‖k' z‖ₑ * ‖g' (y - z)‖ₑ ∂volume ∂volume := by
        refine lintegral_mono fun y => ?_
        rw [convolution_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z => ?_)
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul]
    _ = ∫⁻ z : E, ∫⁻ y : E, ‖k' z‖ₑ * ‖g' (y - z)‖ₑ ∂volume ∂volume :=
        lintegral_lintegral_swap hprod.aemeasurable
    _ = ∫⁻ z : E, ‖k' z‖ₑ * (∫⁻ y : E, ‖g' y‖ₑ ∂volume) ∂volume := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1; exact lintegral_sub_right_eq_self (fun y : E => ‖g' y‖ₑ) z
    _ = (∫⁻ z : E, ‖k' z‖ₑ ∂volume) * (∫⁻ y : E, ‖g' y‖ₑ ∂volume) :=
        lintegral_mul_const' _ _ (by rw [hg_eq]; exact hg.hasFiniteIntegral.ne)
    _ = (∫⁻ z : E, ‖k z‖ₑ ∂volume) * (∫⁻ y : E, ‖g y‖ₑ ∂volume) := by rw [hk_eq, hg_eq]

/-- Exact test-function kernel identities and `u`-independent `L¹ ∩ L^∞` bounds for
`Φ_{δ, ε, ψ}`, `K_u ⋆ Φ`, `Δ K_u ⋆ Φ`, and `Ψ_u`. -/
private lemma testPhi_conv_identities_and_bounds {δ ε : ℝ} (hδ0 : 0 < δ)
    (hε : 0 < ε) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ) :
    let E := EuclideanSpace ℝ (Fin d)
    let Φ : E → ℝ := if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ
    let Ψ : ℝ → E → ℝ := fun u =>
      if δ < 1 then
        besselDualityKernel (1 + δ) ⋆ (heatKernel (u + ε) ⋆ fun y => 2 * ψ y - Δ ψ y)
      else heatKernel (u + ε) ⋆ fun y => ψ y - Δ ψ y
    Integrable Φ volume ∧ (∃ M₀ : ℝ, 0 < M₀ ∧ (∀ x : E, |Φ x| ≤ M₀) ∧
      ∫⁻ x : E, ‖Φ x‖ₑ ∂volume ≤ ENNReal.ofReal M₀) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ {u : ℝ}, 0 < u →
      (∀ y : E, (heatKernel u ⋆ Φ) y - (Δ (heatKernel u : E → ℝ) ⋆ Φ) y = Ψ u y) ∧
      Integrable (heatKernel u ⋆ Φ) volume ∧
      Integrable (Δ (heatKernel u : E → ℝ) ⋆ Φ) volume ∧
      Integrable (Ψ u) volume ∧
      (∀ y : E, |(heatKernel u ⋆ Φ) y| ≤ M ∧ |(Δ (heatKernel u : E → ℝ) ⋆ Φ) y| ≤ M ∧
        |Ψ u y| ≤ M) ∧
      ∫⁻ y : E, ‖(heatKernel u ⋆ Φ) y‖ₑ ∂volume ≤ ENNReal.ofReal M ∧
      ∫⁻ y : E, ‖(Δ (heatKernel u : E → ℝ) ⋆ Φ) y‖ₑ ∂volume ≤ ENNReal.ofReal M ∧
      ∫⁻ y : E, ‖Ψ u y‖ₑ ∂volume ≤ ENNReal.ofReal M := by
  intro E Φ Ψ
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hΔψ_int : Integrable (Δ ψ) volume :=
    hψ.continuous_laplacian.integrable_of_hasCompactSupport hcψ.laplacian
  obtain ⟨M₁, hM₁⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  obtain ⟨M₂, hM₂⟩ := hψ.continuous_laplacian.bounded_above_of_compact_support hcψ.laplacian
  have hM₁' : ∀ x : E, |ψ x| ≤ M₁ := fun x => by simpa [Real.norm_eq_abs] using hM₁ x
  have hM₂' : ∀ x : E, |Δ ψ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (ψ 0)).trans (hM₁' 0)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (Δ ψ 0)).trans (hM₂' 0)
  have hKε := integrable_heatKernel (E := E) hε
  have hK_norm (v : ℝ) (hv : 0 < v) : ∫⁻ z : E, ‖heatKernel v z‖ₑ ∂volume = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel (E := E) hv)
      (.of_forall fun z => (heatKernel_pos hv z).le)
    rw [integral_heatKernel hv, ENNReal.ofReal_one] at h1
    refine (lintegral_congr fun z => ?_).trans h1.symm
    rw [Real.eNorm_eq_ofReal (heatKernel_pos hv z).le]
  have hK_abs (v : ℝ) (hv : 0 < v) : ∫ z : E, |heatKernel v z| = 1 := by
    simpa [abs_of_nonneg (heatKernel_pos hv _).le] using integral_heatKernel (E := E) hv
  have hG_norm (hδlt : δ < 1) : ∫⁻ z : E, ‖besselKernel (1 - δ) z‖ₑ ∂volume = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (integrable_besselKernel (E := E) (sub_pos.2 hδlt))
      (.of_forall fun z => besselKernel_nonneg (sub_pos.2 hδlt) z)
    rw [integral_besselKernel (sub_pos.2 hδlt), ENNReal.ofReal_one] at h1
    refine (lintegral_congr fun z => ?_).trans h1.symm
    rw [Real.eNorm_eq_ofReal (besselKernel_nonneg (sub_pos.2 hδlt) z)]
  have hG_abs (hδlt : δ < 1) : ∫ z : E, |besselKernel (1 - δ) z| = 1 := by
    simpa [abs_of_nonneg (besselKernel_nonneg (sub_pos.2 hδlt) _)] using
      integral_besselKernel (E := E) (sub_pos.2 hδlt)
  have hKεψ_cont : Continuous (heatKernel ε ⋆ ψ) :=
    continuous_convolution_of_integrable_of_bdd_continuous hKε hψ.continuous M₁ hM₁'
  have hKεψ_bd : ∀ x : E, |(heatKernel ε ⋆ ψ) x| ≤ M₁ := fun x => by
    simpa [hK_abs ε hε] using abs_convolution_le_of_bdd hKε hψ.continuous hM₁' x
  have hKεψ_int : Integrable (heatKernel ε ⋆ ψ) volume := integrable_convolution_real hKε hψ_int
  have hKεψ_l1 : ∫⁻ y : E, ‖(heatKernel ε ⋆ ψ) y‖ₑ ∂volume ≤ ∫⁻ y : E, ‖ψ y‖ₑ ∂volume :=
    (lintegral_enorm_conv_le hKε hψ_int).trans_eq (by rw [hK_norm ε hε, one_mul])
  set I₁ : ℝ := (∫⁻ y : E, ‖ψ y‖ₑ ∂volume).toReal
  set I₂ : ℝ := (∫⁻ y : E, ‖Δ ψ y‖ₑ ∂volume).toReal
  have hI₁_eq : ∫⁻ y : E, ‖ψ y‖ₑ ∂volume = ENNReal.ofReal I₁ :=
    (ENNReal.ofReal_toReal hψ_int.hasFiniteIntegral.ne).symm
  have hI₂_eq : ∫⁻ y : E, ‖Δ ψ y‖ₑ ∂volume = ENNReal.ofReal I₂ :=
    (ENNReal.ofReal_toReal hΔψ_int.hasFiniteIntegral.ne).symm
  have hI₁_nn : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₂_nn : 0 ≤ I₂ := ENNReal.toReal_nonneg
  set M : ℝ := 2 * (M₁ + M₂ + I₁ + I₂ + 1)
  have hM_pos : 0 < M := by positivity
  have hΦ_props : Integrable Φ volume ∧ (∀ x : E, |Φ x| ≤ M) ∧
      ∫⁻ x : E, ‖Φ x‖ₑ ∂volume ≤ ENNReal.ofReal M := by
    by_cases hδlt : δ < 1
    · have hG := integrable_besselKernel (E := E) (sub_pos.2 hδlt)
      simp only [Φ, ite_eq_left hδlt]
      refine ⟨integrable_convolution_real hG hKεψ_int, fun x => ?_, ?_⟩
      · have hbd := abs_convolution_le_of_bdd hG hKεψ_cont hKεψ_bd x
        rw [hG_abs hδlt, mul_one] at hbd; linarith
      · exact (lintegral_enorm_conv_le hG hKεψ_int).trans (by
          rw [hG_norm hδlt, one_mul]
          exact hKεψ_l1.trans (by rw [hI₁_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)))
    · simp only [Φ, ite_eq_right hδlt]
      exact ⟨hKεψ_int, fun x => (hKεψ_bd x).trans (by linarith),
        hKεψ_l1.trans (by rw [hI₁_eq]; exact ENNReal.ofReal_le_ofReal (by linarith))⟩
  refine ⟨hΦ_props.1, ⟨M, hM_pos, hΦ_props.2⟩, M, hM_pos, fun {u} hu => ?_⟩
  have hue : 0 < u + ε := add_pos hu hε
  have hKu := integrable_heatKernel (E := E) hu
  have hKue := integrable_heatKernel (E := E) hue
  have hΔKu := integrable_laplacian_heatKernel (d := d) hu
  have hKuψ_eq : heatKernel u ⋆ (heatKernel ε ⋆ ψ) = heatKernel (u + ε) ⋆ ψ :=
    heatKernel_conv_heatKernel_conv hu hε hψ.continuous hcψ
  have hΔKuψ_eq : Δ (heatKernel u : E → ℝ) ⋆ (heatKernel ε ⋆ ψ) = heatKernel (u + ε) ⋆ Δ ψ :=
    laplacian_heatKernel_conv_heatKernel_conv hu hε hψ hcψ
  have hKueψ_int : Integrable (heatKernel (u + ε) ⋆ ψ) volume :=
    integrable_convolution_real hKue hψ_int
  have hKueΔψ_int : Integrable (heatKernel (u + ε) ⋆ Δ ψ) volume :=
    integrable_convolution_real hKue hΔψ_int
  have hKueψ_cont : Continuous (heatKernel (u + ε) ⋆ ψ) :=
    continuous_convolution_of_integrable_of_bdd_continuous hKue hψ.continuous M₁ hM₁'
  have hKueΔψ_cont : Continuous (heatKernel (u + ε) ⋆ Δ ψ) :=
    continuous_convolution_of_integrable_of_bdd_continuous hKue hψ.continuous_laplacian M₂ hM₂'
  have hKueψ_bd : ∀ y : E, |(heatKernel (u + ε) ⋆ ψ) y| ≤ M₁ := fun y => by
    simpa [hK_abs (u + ε) hue] using abs_convolution_le_of_bdd hKue hψ.continuous hM₁' y
  have hKueΔψ_bd : ∀ y : E, |(heatKernel (u + ε) ⋆ Δ ψ) y| ≤ M₂ := fun y => by
    simpa [hK_abs (u + ε) hue] using abs_convolution_le_of_bdd hKue hψ.continuous_laplacian hM₂' y
  have hKueψ_l1 : ∫⁻ y : E, ‖(heatKernel (u + ε) ⋆ ψ) y‖ₑ ∂volume ≤ ENNReal.ofReal I₁ := by
    rw [← hI₁_eq]
    exact (lintegral_enorm_conv_le hKue hψ_int).trans_eq (by rw [hK_norm (u + ε) hue, one_mul])
  have hKueΔψ_l1 : ∫⁻ y : E, ‖(heatKernel (u + ε) ⋆ Δ ψ) y‖ₑ ∂volume ≤ ENNReal.ofReal I₂ := by
    rw [← hI₂_eq]
    exact (lintegral_enorm_conv_le hKue hΔψ_int).trans_eq (by rw [hK_norm (u + ε) hue, one_mul])
  have hconv_sub {k g₁ g₂ : E → ℝ} (hk : Integrable k volume)
      (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {B₁ B₂ : ℝ}
      (hb₁ : ∀ x, |g₁ x| ≤ B₁) (hb₂ : ∀ x, |g₂ x| ≤ B₂) (y : E) :
      (k ⋆ g₁) y - (k ⋆ g₂) y = (k ⋆ fun z => g₁ z - g₂ z) y := by
    have hmul_int {g : E → ℝ} {B : ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) :
        Integrable (fun z : E => k z * g (y - z)) volume :=
      (hk.norm.mul_const B).mono'
        (hk.aestronglyMeasurable.mul
          (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hb _) (norm_nonneg _))
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    exact (integral_sub (hmul_int hg₁ hb₁) (hmul_int hg₂ hb₂)).symm
  have hKue_sub : ∀ y : E,
      (heatKernel (u + ε) ⋆ ψ) y - (heatKernel (u + ε) ⋆ Δ ψ) y =
        (heatKernel (u + ε) ⋆ fun z => ψ z - Δ ψ z) y :=
    hconv_sub hKue hψ.continuous hψ.continuous_laplacian hM₁' hM₂'
  have hKuΦ_eq (hδlt : δ < 1) :
      heatKernel u ⋆ Φ = besselKernel (1 - δ) ⋆ (heatKernel (u + ε) ⋆ ψ) := by
    ext y; simp only [Φ, ite_eq_left hδlt]
    rw [convolution_assoc_comm_real hKu (integrable_besselKernel (sub_pos.2 hδlt))
      hKεψ_int hKεψ_cont hKεψ_bd, hKuψ_eq]
  have hΔKuΦ_eq (hδlt : δ < 1) :
      Δ (heatKernel u : E → ℝ) ⋆ Φ = besselKernel (1 - δ) ⋆ (heatKernel (u + ε) ⋆ Δ ψ) := by
    ext y; simp only [Φ, ite_eq_left hδlt]
    rw [convolution_assoc_comm_real hΔKu (integrable_besselKernel (sub_pos.2 hδlt))
      hKεψ_int hKεψ_cont hKεψ_bd, hΔKuψ_eq]
  have hsub_eq : ∀ y : E, (heatKernel u ⋆ Φ) y - (Δ (heatKernel u : E → ℝ) ⋆ Φ) y = Ψ u y := by
    intro y
    by_cases hδlt : δ < 1
    · have hG := integrable_besselKernel (E := E) (sub_pos.2 hδlt)
      rw [hKuΦ_eq hδlt, hΔKuΦ_eq hδlt]; simp only [Ψ, ite_eq_left hδlt]
      rw [besselDualityKernel_conv_heatKernel_two_sub_laplacian_det hδ0 hδlt hue hψ hcψ,
        hconv_sub hG hKueψ_cont hKueΔψ_cont hKueψ_bd hKueΔψ_bd y]
      have hfn : (fun z : E => (heatKernel (u + ε) ⋆ ψ) z - (heatKernel (u + ε) ⋆ Δ ψ) z) =
          heatKernel (u + ε) ⋆ fun z => ψ z - Δ ψ z := funext hKue_sub
      rw [hfn]
    · simp only [Φ, Ψ, ite_eq_right hδlt, hKuψ_eq, hΔKuψ_eq, hKue_sub]; rfl
  have h1_int := integrable_convolution_real hKu hΦ_props.1
  have h2_int := integrable_convolution_real hΔKu hΦ_props.1
  have h3_int : Integrable (Ψ u) volume := (h1_int.sub h2_int).congr (.of_forall hsub_eq)
  have h1_bd : ∀ y : E, |(heatKernel u ⋆ Φ) y| ≤ M₁ + M₂ := fun y => by
    by_cases hδlt : δ < 1
    · rw [hKuΦ_eq hδlt]
      have hb := abs_convolution_le_of_bdd (integrable_besselKernel (E := E) (sub_pos.2 hδlt))
        hKueψ_cont hKueψ_bd y
      rw [hG_abs hδlt, mul_one] at hb; linarith
    · simp only [Φ, ite_eq_right hδlt, hKuψ_eq]; linarith [hKueψ_bd y]
  have h2_bd : ∀ y : E, |(Δ (heatKernel u : E → ℝ) ⋆ Φ) y| ≤ M₁ + M₂ := fun y => by
    by_cases hδlt : δ < 1
    · rw [hΔKuΦ_eq hδlt]
      have hb := abs_convolution_le_of_bdd (integrable_besselKernel (E := E) (sub_pos.2 hδlt))
        hKueΔψ_cont hKueΔψ_bd y
      rw [hG_abs hδlt, mul_one] at hb; linarith
    · simp only [Φ, ite_eq_right hδlt, hΔKuψ_eq]; linarith [hKueΔψ_bd y]
  have h1_l1 : ∫⁻ y : E, ‖(heatKernel u ⋆ Φ) y‖ₑ ∂volume ≤ ENNReal.ofReal I₁ := by
    by_cases hδlt : δ < 1
    · rw [hKuΦ_eq hδlt]
      exact (lintegral_enorm_conv_le (integrable_besselKernel (sub_pos.2 hδlt)) hKueψ_int).trans
        (by rw [hG_norm hδlt, one_mul]; exact hKueψ_l1)
    · simp only [Φ, ite_eq_right hδlt, hKuψ_eq]; exact hKueψ_l1
  have h2_l1 : ∫⁻ y : E, ‖(Δ (heatKernel u : E → ℝ) ⋆ Φ) y‖ₑ ∂volume ≤ ENNReal.ofReal I₂ := by
    by_cases hδlt : δ < 1
    · rw [hΔKuΦ_eq hδlt]
      exact (lintegral_enorm_conv_le (integrable_besselKernel (sub_pos.2 hδlt)) hKueΔψ_int).trans
        (by rw [hG_norm hδlt, one_mul]; exact hKueΔψ_l1)
    · simp only [Φ, ite_eq_right hδlt, hΔKuψ_eq]; exact hKueΔψ_l1
  have h3_l1 : ∫⁻ y : E, ‖Ψ u y‖ₑ ∂volume ≤ ENNReal.ofReal M := by
    calc ∫⁻ y : E, ‖Ψ u y‖ₑ ∂volume
        ≤ ∫⁻ y : E, (‖(heatKernel u ⋆ Φ) y‖ₑ + ‖(Δ (heatKernel u : E → ℝ) ⋆ Φ) y‖ₑ) ∂volume :=
          lintegral_mono fun y => by rw [← hsub_eq y]; exact eNorm_sub_le
      _ = (∫⁻ y : E, ‖(heatKernel u ⋆ Φ) y‖ₑ ∂volume) +
            (∫⁻ y : E, ‖(Δ (heatKernel u : E → ℝ) ⋆ Φ) y‖ₑ ∂volume) :=
          lintegral_add_left' h1_int.aestronglyMeasurable.eNorm _
      _ ≤ ENNReal.ofReal (I₁ + I₂) := by
          rw [ENNReal.ofReal_add hI₁_nn hI₂_nn]; exact add_le_add h1_l1 h2_l1
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hsub_eq, h1_int, h2_int, h3_int, fun y => ⟨(h1_bd y).trans (by linarith),
    (h2_bd y).trans (by linarith), ?_⟩,
    h1_l1.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    h2_l1.trans (ENNReal.ofReal_le_ofReal (by linarith)), h3_l1⟩
  rw [← hsub_eq y]; exact (abs_sub _ _).trans (by linarith [h1_bd y, h2_bd y])

/-- Generic Fubini pairing identity for a space-time convolution kernel `K(t - s, x - y)` that is
spatially even and has a uniform `L¹` bound `∫ |K(u, z)| ≤ B`. -/
private lemma integral_spacetimeConv_mul_eq {T p B M₀ : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_even : ∀ u z, K (u, -z) = K (u, z))
    (hK_l1 : ∀ u, ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖K (u, z)‖ₑ ∂volume ≤ ENNReal.ofReal B)
    {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH_sm : StronglyMeasurable H)
    (hH_fin : ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖H z‖ₑ ^ p ∂volume < ⊤)
    (hH_supp : ∀ s y, s ∉ Set.Ioc 0 T → H (s, y) = 0)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_int : Integrable Φ volume)
    (hΦ_bdd : ∀ x, |Φ x| ≤ M₀) (hΦ_l1 : ∫⁻ x, ‖Φ x‖ₑ ∂volume ≤ ENNReal.ofReal M₀)
    (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ((K ⋆ H) (t, x)) * Φ x) volume ∧
    IntegrableOn (fun s : ℝ => ∫ y : EuclideanSpace ℝ (Fin d),
      H (s, y) * ((fun z => K (t - s, z)) ⋆ Φ) y) (Set.Ioc 0 T) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin d), ((K ⋆ H) (t, x)) * Φ x =
      ∫ s in Set.Ioc 0 T, ∫ y : EuclideanSpace ℝ (Fin d),
        H (s, y) * ((fun z => K (t - s, z)) ⋆ Φ) y := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × (ℝ × E) → ℝ := fun q => K (t - q.2.1, q.1 - q.2.2) * H q.2 * Φ q.1
  have hF_meas : AEStronglyMeasurable F
      ((volume : Measure E).prod (volume : Measure (ℝ × E))) := by
    have h1 : Measurable (fun q : E × (ℝ × E) => K (t - q.2.1, q.1 - q.2.2)) :=
      hK_meas.comp ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    exact ((h1.aestronglyMeasurable.mul
      (hH_sm.measurable.comp measurable_snd).aestronglyMeasurable).mul
      (hΦ_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hF_int : Integrable F ((volume : Measure E).prod (volume : Measure (ℝ × E))) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hF_meas.eNorm]
    have hinner : ∀ w : ℝ × E, ∫⁻ x : E, ‖F (x, w)‖ₑ ∂volume ≤
        ‖H w‖ₑ * ∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume := fun w => by
      have hrew : ∀ x : E, ‖F (x, w)‖ₑ = ‖H w‖ₑ * (‖K (t - w.1, x - w.2)‖ₑ * ‖Φ x‖ₑ) := fun x => by
        dsimp only [F]; rw [eNorm_mul, eNorm_mul]; ring
      simp_rw [hrew, lintegral_const_mul' _ _ eNorm_ne_top]; exact le_rfl
    have hW_bd (w : ℝ × E) :
        ∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume ≤ ENNReal.ofReal (B * M₀) := by
      calc ∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume
          ≤ ∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ * ENNReal.ofReal M₀ ∂volume :=
            lintegral_mono fun x => mul_le_mul_right
              ((Real.eNorm_eq_ofReal_abs (Φ x)).trans_le (ENNReal.ofReal_le_ofReal (hΦ_bdd x))) _
        _ = (∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ ∂volume) * ENNReal.ofReal M₀ :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = (∫⁻ z : E, ‖K (t - w.1, z)‖ₑ ∂volume) * ENNReal.ofReal M₀ := by
            congr 1; exact lintegral_sub_right_eq_self (fun z => ‖K (t - w.1, z)‖ₑ) w.2
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal M₀ := mul_le_mul_left (hK_l1 (t - w.1)) _
        _ = ENNReal.ofReal (B * M₀) := (ENNReal.ofReal_mul hB).symm
    have hW_l1 (s : ℝ) :
        ∫⁻ y : E, ∫⁻ x : E, ‖K (t - s, x - y)‖ₑ * ‖Φ x‖ₑ ∂volume ∂volume ≤
          ENNReal.ofReal (B * M₀) := by
      have hm : AEMeasurable (fun q : E × E => ‖K (t - s, q.2 - q.1)‖ₑ * ‖Φ q.2‖ₑ)
          ((volume : Measure E).prod volume) :=
        (hK_meas.comp (measurable_const.prodMk
          (measurable_snd.sub measurable_fst))).eNorm.aemeasurable.mul
          (hΦ_int.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      rw [lintegral_lintegral_swap hm]
      calc ∫⁻ x : E, ∫⁻ y : E, ‖K (t - s, x - y)‖ₑ * ‖Φ x‖ₑ ∂volume ∂volume
          = ∫⁻ x : E, (∫⁻ y : E, ‖K (t - s, x - y)‖ₑ ∂volume) * ‖Φ x‖ₑ ∂volume :=
            lintegral_congr fun x => lintegral_mul_const' _ _ eNorm_ne_top
        _ = ∫⁻ x : E, (∫⁻ z : E, ‖K (t - s, z)‖ₑ ∂volume) * ‖Φ x‖ₑ ∂volume := by
            refine lintegral_congr fun x => ?_
            congr 1; exact lintegral_sub_left_eq_self (fun z => ‖K (t - s, z)‖ₑ) x
        _ ≤ ∫⁻ x : E, ENNReal.ofReal B * ‖Φ x‖ₑ ∂volume :=
            lintegral_mono fun x => mul_le_mul_left (hK_l1 (t - s)) _
        _ = ENNReal.ofReal B * ∫⁻ x : E, ‖Φ x‖ₑ ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal M₀ := mul_le_mul_right hΦ_l1 _
        _ = ENNReal.ofReal (B * M₀) := (ENNReal.ofReal_mul hB).symm
    have hsplit : ∫⁻ w : ℝ × E, ‖H w‖ₑ * ∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume
        ∂volume < ⊤ := by
      have hdom : ∀ w : ℝ × E, ‖H w‖ₑ * ∫⁻ x : E, ‖K (t - w.1, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume ≤
          ENNReal.ofReal (B * M₀) * ‖H w‖ₑ ^ p +
            (Set.Ioc 0 T).indicator
              (fun s => ∫⁻ x : E, ‖K (t - s, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume) w.1 := by
        intro w
        by_cases hw : w.1 ∈ Set.Ioc 0 T
        · rw [Set.indicator_of_mem hw]; exact mul_le_mul_rpow_add_ennreal hp (hW_bd w)
        · rw [hH_supp w.1 w.2 hw, eNorm_zero, zero_mul]; exact bot_le
      have hm1 : AEMeasurable (fun w : ℝ × E => ENNReal.ofReal (B * M₀) * ‖H w‖ₑ ^ p) volume :=
        ((hH_sm.eNorm.pow_const p).const_mul _).aemeasurable
      refine lt_of_le_of_lt (lintegral_mono hdom) ?_
      rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_fin, ?_⟩
      have hm2 : AEMeasurable (fun q : (ℝ × E) × E =>
          (Set.Ioc 0 T).indicator (fun s => ‖K (t - s, q.2 - q.1.2)‖ₑ * ‖Φ q.2‖ₑ) q.1.1)
          ((volume : Measure (ℝ × E)).prod volume) := by
        have hmK : Measurable (fun q : (ℝ × E) × E => ‖K (t - q.1.1, q.2 - q.1.2)‖ₑ) :=
          (hK_meas.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.sub (measurable_snd.comp measurable_fst)))).eNorm
        have hmΦ : AEMeasurable (fun q : (ℝ × E) × E => ‖Φ q.2‖ₑ)
            ((volume : Measure (ℝ × E)).prod volume) :=
          hΦ_int.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        exact (hmK.aemeasurable.mul hmΦ).indicator
          (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
      have hrew2 : ∀ w : ℝ × E,
          (Set.Ioc 0 T).indicator (fun s => ∫⁻ x : E, ‖K (t - s, x - w.2)‖ₑ * ‖Φ x‖ₑ ∂volume) w.1 =
            ∫⁻ x : E, (Set.Ioc 0 T).indicator
              (fun s => ‖K (t - s, x - w.2)‖ₑ * ‖Φ x‖ₑ) w.1 ∂volume := fun w => by
        by_cases hw : w.1 ∈ Set.Ioc 0 T <;> simp [hw]
      simp_rw [hrew2]
      rw [Measure.volume_eq_prod, lintegral_prod _ hm2.lintegral_prod_right']
      calc ∫⁻ s : ℝ, ∫⁻ y : E, ∫⁻ x : E, (Set.Ioc 0 T).indicator
              (fun s => ‖K (t - s, x - y)‖ₑ * ‖Φ x‖ₑ) s ∂volume ∂volume ∂volume
          ≤ ∫⁻ s : ℝ, (Set.Ioc 0 T).indicator (fun _ => ENNReal.ofReal (B * M₀)) s ∂volume := by
            refine lintegral_mono fun s => ?_
            by_cases hs : s ∈ Set.Ioc 0 T
            · simp only [Set.indicator_of_mem hs]; exact hW_l1 s
            · simp [hs]
        _ = ENNReal.ofReal (B * M₀) * volume (Set.Ioc 0 T) :=
            lintegral_indicator_const measurableSet_Ioc _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    exact (lintegral_mono hinner).trans_lt hsplit
  have hleft_eq : ∀ x : E, (∫ w : ℝ × E, F (x, w)) = ((K ⋆ H) (t, x)) * Φ x := fun x => by
    rw [convolution_lsmul_swap, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [F, smul_eq_mul]
    rw [show (t - w.1, x - w.2) = (t, x) - w from rfl]
  have hleft_int : Integrable (fun x : E => ((K ⋆ H) (t, x)) * Φ x) volume :=
    hF_int.integral_prod_left.congr (.of_forall hleft_eq)
  have hright_eq : ∀ s y, ∫ x : E, F (x, (s, y)) =
      H (s, y) * ((fun z => K (t - s, z)) ⋆ Φ) y := fun s y => by
    have hpull : ∫ x : E, F (x, (s, y)) = H (s, y) * ∫ x : E, K (t - s, y - x) * Φ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only [F]
      rw [show x - y = -(y - x) by abel, hK_even (t - s) (y - x)]
      ring
    rw [hpull, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    rfl
  have hright_int_prod : Integrable (fun w : ℝ × E => ∫ x : E, F (x, w)) volume :=
    hF_int.integral_prod_right
  have hright_int_s : IntegrableOn (fun s : ℝ =>
      ∫ y : E, H (s, y) * ((fun z => K (t - s, z)) ⋆ Φ) y) (Set.Ioc 0 T) volume := by
    have h1 : Integrable (fun s : ℝ => ∫ y : E, ∫ x : E, F (x, (s, y))) volume := by
      have hr' : Integrable (fun w : ℝ × E => ∫ x : E, F (x, w))
          ((volume : Measure ℝ).prod (volume : Measure E)) := by
        simpa only [Measure.volume_eq_prod] using hright_int_prod
      exact hr'.integral_prod_left
    exact (h1.congr (.of_forall fun s =>
      integral_congr_ae (.of_forall fun y => hright_eq s y))).integrableOn
  refine ⟨hleft_int, hright_int_s, ?_⟩
  have hlhs : ∫ x : E, ((K ⋆ H) (t, x)) * Φ x = ∫ x : E, ∫ w : ℝ × E, F (x, w) :=
    integral_congr_ae (.of_forall fun x => (hleft_eq x).symm)
  rw [hlhs, integral_integral_swap hF_int, Measure.volume_eq_prod,
    integral_prod _ (by simpa only [Measure.volume_eq_prod] using hright_int_prod)]
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Ioc 0 T
  · rw [Set.indicator_of_mem hs]
    exact integral_congr_ae (.of_forall fun y => hright_eq s y)
  · rw [Set.indicator_of_notMem hs]
    have h0 : ∀ y : E, ∫ x : E, F (x, (s, y)) = 0 := fun y => by
      simp [F, hH_supp s y hs]
    simp [h0]

private noncomputable abbrev detTestPhi (d : ℕ) (δ ε : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ

private noncomputable abbrev detTestPsi (d : ℕ) (δ ε : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  if δ < 1 then
    besselDualityKernel (1 + δ) ⋆ (heatKernel (u + ε) ⋆ fun y => 2 * ψ y - Δ ψ y)
  else heatKernel (u + ε) ⋆ fun y => ψ y - Δ ψ y

/-- Exact deterministic pairing limit as `η ↓ 0` for a single realization `H ∈ L^p(ℝ × ℝ^d)`
supported in `(0, T] × ℝ^d`. -/
private theorem tendsto_integral_parabolicDiff_mul_testPhi {T p δ ε : ℝ}
    (hp : 1 ≤ p) (hδ0 : 0 < δ) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ)
    {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH_sm : StronglyMeasurable H)
    (hH_fin : ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖H z‖ₑ ^ p ∂volume < ⊤)
    (hH_supp : ∀ s y, s ∉ Set.Ioc 0 T → H (s, y) = 0)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n) (hη_lim : Tendsto η atTop (𝓝 0)) :
    let E := EuclideanSpace ℝ (Fin d)
    Tendsto (fun n : ℕ =>
      ∫ x : E, (parabolicHeatOp d T H (t, x) - parabolicLapOp d (η n) T H (t, x)) *
        detTestPhi d δ ε ψ x)
      atTop (𝓝 (∫ s in Set.Ioc 0 t, ∫ y : E, H (s, y) * detTestPsi d δ ε ψ (t - s) y)) := by
  intro E
  let Φ : E → ℝ := detTestPhi d δ ε ψ
  let Ψ : ℝ → E → ℝ := detTestPsi d δ ε ψ
  change Tendsto (fun n : ℕ =>
    ∫ x : E, (parabolicHeatOp d T H (t, x) - parabolicLapOp d (η n) T H (t, x)) * Φ x)
    atTop (𝓝 (∫ s in Set.Ioc 0 t, ∫ y : E, H (s, y) * Ψ (t - s) y))
  obtain ⟨hΦ_int, ⟨M₀, hM₀_pos, hΦ_bdd, hΦ_l1⟩, M, hM_pos, hconv⟩ :=
    testPhi_conv_identities_and_bounds (d := d) hδ0 hε hψ hcψ
  let g₁ : ℝ → ℝ := fun s => ∫ y : E, H (s, y) * (heatKernel (t - s) ⋆ Φ) y
  let g₂ : ℝ → ℝ := fun s => ∫ y : E, H (s, y) * (Δ (heatKernel (t - s) : E → ℝ) ⋆ Φ) y
  let g₃ : ℝ → ℝ := fun s => ∫ y : E, H (s, y) * Ψ (t - s) y
  have hsub_tT : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
  have hne_t_ae : ∀ᵐ s : ℝ ∂volume, s ≠ t := ae_iff.mpr (by simp)
  -- Heat term: integrability and Fubini identity on `Ioc 0 t`.
  have hP_all : Integrable (fun x : E => parabolicHeatOp d T H (t, x) * Φ x) volume ∧
      IntegrableOn g₁ (Set.Ioc 0 t) volume ∧
      ∫ x : E, parabolicHeatOp d T H (t, x) * Φ x = ∫ s in Set.Ioc 0 t, g₁ s := by
    have hK_l1 : ∀ u : ℝ, ∫⁻ z : E, ‖parabolicHeatKernel d T (u, z)‖ₑ ∂volume ≤
        ENNReal.ofReal 1 := fun u => by
      by_cases hu : 0 < u ∧ u ≤ T
      · have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel (E := E) hu.1)
          (.of_forall fun z => (heatKernel_pos hu.1 z).le)
        rw [integral_heatKernel hu.1] at h1
        refine ((lintegral_congr fun z => ?_).trans h1.symm).le
        have hval : parabolicHeatKernel d T (u, z) = heatKernel u z := by
          change (if 0 < u ∧ u ≤ T then heatKernel u z else 0) = heatKernel u z
          rw [ite_eq_left hu]
        rw [hval, Real.eNorm_eq_ofReal (heatKernel_pos hu.1 z).le]
      · simp [fun z : E => parabolicHeatKernel_of_not_mem (z := (u, z)) hu]
    have hK_even : ∀ u z, parabolicHeatKernel d T (u, -z) = parabolicHeatKernel d T (u, z) := by
      intro u z
      change (if 0 < u ∧ u ≤ T then heatKernel u (-z) else 0) =
        (if 0 < u ∧ u ≤ T then heatKernel u z else 0)
      simp only [heatKernel_neg]
    obtain ⟨hP_int, hP_int_s, hP_eq⟩ := integral_spacetimeConv_mul_eq hp zero_le_one
      (measurable_parabolicHeatKernel d T) hK_even hK_l1 hH_sm hH_fin hH_supp
      hΦ_int hΦ_bdd hΦ_l1 t
    have hker_eq {s : ℝ} (hts : 0 < t - s ∧ t - s ≤ T) :
        (fun z : EuclideanSpace ℝ (Fin d) => parabolicHeatKernel d T (t - s, z)) =
          heatKernel (t - s) := funext fun z => by
      change (if 0 < t - s ∧ t - s ≤ T then heatKernel (t - s) z else 0) = heatKernel (t - s) z
      rw [ite_eq_left hts]
    have hP_ae_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
        (∫ y : E, H (s, y) * ((fun z => parabolicHeatKernel d T (t - s, z)) ⋆ Φ) y) = g₁ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_t_ae] with s hs hne
      have hts : 0 < t - s ∧ t - s ≤ T :=
        ⟨sub_pos.2 (lt_of_le_of_ne hs.2 hne), by linarith [hs.1, ht.2]⟩
      dsimp only [g₁]; rw [hker_eq hts]
    refine ⟨hP_int, (hP_int_s.mono_set hsub_tT).congr_fun_ae hP_ae_eq, ?_⟩
    have hPdef : ∀ x : E, parabolicHeatOp d T H (t, x) = (parabolicHeatKernel d T ⋆ H) (t, x) :=
      fun _ => rfl
    simp_rw [hPdef]; rw [hP_eq, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hne_t_ae] with s hne
    by_cases hsT : s ∈ Set.Ioc 0 T
    · by_cases hst : s < t
      · have hst' : s ∈ Set.Ioc 0 t := ⟨hsT.1, hst.le⟩
        have hts : 0 < t - s ∧ t - s ≤ T := ⟨sub_pos.2 hst, by linarith [hsT.1, ht.2]⟩
        rw [Set.indicator_of_mem hsT, Set.indicator_of_mem hst']
        dsimp only [g₁]; rw [hker_eq hts]
      · have hnot : s ∉ Set.Ioc 0 t := fun h => hst (lt_of_le_of_ne h.2 hne)
        have hnotK : ¬ (0 < t - s ∧ t - s ≤ T) := fun h => hst (sub_pos.1 h.1)
        rw [Set.indicator_of_mem hsT, Set.indicator_of_notMem hnot]
        have hk0 : (fun z : E => parabolicHeatKernel d T (t - s, z)) = 0 :=
          funext fun z => parabolicHeatKernel_of_not_mem hnotK
        rw [hk0]; simp
    · have hnot : s ∉ Set.Ioc 0 t := fun h => hsT (hsub_tT h)
      rw [Set.indicator_of_notMem hsT, Set.indicator_of_notMem hnot]
  -- Truncated Laplacian term: integrability and Fubini identity on `Ioc 0 t`.
  have hL_all (n : ℕ) :
      Integrable (fun x : E => parabolicLapOp d (η n) T H (t, x) * Φ x) volume ∧
      IntegrableOn ((Set.Ioc 0 (t - η n)).indicator g₂) (Set.Ioc 0 t) volume ∧
      ∫ x : E, parabolicLapOp d (η n) T H (t, x) * Φ x =
        ∫ s in Set.Ioc 0 t, (Set.Ioc 0 (t - η n)).indicator g₂ s := by
    have hB_pos : 0 ≤ lapHeatL1Const d / η n :=
      div_nonneg (lapHeatL1Const_pos d).le (hη_pos n).le
    have hK_l1 : ∀ u : ℝ, ∫⁻ z : E, ‖parabolicLapKernel d (η n) T (u, z)‖ₑ ∂volume ≤
        ENNReal.ofReal (lapHeatL1Const d / η n) := fun u => by
      by_cases hu : η n ≤ u ∧ u ≤ T
      · have hu0 : 0 < u := (hη_pos n).trans_le hu.1
        have h1 := ofReal_integral_eq_lintegral_ofReal
          (integrable_laplacian_heatKernel (d := d) hu0).abs (.of_forall fun _ => abs_nonneg _)
        have hrew : (∫⁻ z : E, ‖parabolicLapKernel d (η n) T (u, z)‖ₑ ∂volume) =
            ENNReal.ofReal (∫ z : E, |Δ (heatKernel u : E → ℝ) z|) := by
          rw [h1]; refine lintegral_congr fun z => ?_
          rw [parabolicLapKernel_of_mem hu, Real.eNorm_eq_ofReal_abs]
        rw [hrew]
        exact ENNReal.ofReal_le_ofReal ((integral_abs_laplacian_heatKernel_le hu0).trans
          (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le (hη_pos n) hu.1))
      · simp [fun z : E => parabolicLapKernel_of_not_mem (z := (u, z)) hu]
    have hK_even : ∀ u z,
        parabolicLapKernel d (η n) T (u, -z) = parabolicLapKernel d (η n) T (u, z) := by
      intro u z
      simp only [parabolicLapKernel_apply, laplacian_heatKernel, heatKernel_neg, norm_neg]
    obtain ⟨hL_int, hL_int_s, hL_eq⟩ := integral_spacetimeConv_mul_eq hp hB_pos
      (measurable_parabolicLapKernel d (η n) T) hK_even hK_l1 hH_sm hH_fin hH_supp
      hΦ_int hΦ_bdd hΦ_l1 t
    have hL_pt (s : ℝ) (hsT : s ∈ Set.Ioc 0 T) :
        (∫ y : E, H (s, y) * ((fun z => parabolicLapKernel d (η n) T (t - s, z)) ⋆ Φ) y) =
          (Set.Ioc 0 (t - η n)).indicator g₂ s := by
      by_cases hsη : s ∈ Set.Ioc 0 (t - η n)
      · have hts : η n ≤ t - s ∧ t - s ≤ T := ⟨by linarith [hsη.2], by linarith [hsT.1, ht.2]⟩
        rw [Set.indicator_of_mem hsη]
        have hk : (fun z : EuclideanSpace ℝ (Fin d) => parabolicLapKernel d (η n) T (t - s, z)) =
            Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin d) → ℝ) :=
          funext fun z => parabolicLapKernel_of_mem hts
        dsimp only [g₂]; rw [hk]
      · have hnotK : ¬ (η n ≤ t - s ∧ t - s ≤ T) := fun h => hsη ⟨hsT.1, by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hsη]
        have hk0 : (fun z : E => parabolicLapKernel d (η n) T (t - s, z)) = 0 :=
          funext fun z => parabolicLapKernel_of_not_mem hnotK
        rw [hk0]; simp
    have hL_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
        (∫ y : E, H (s, y) * ((fun z => parabolicLapKernel d (η n) T (t - s, z)) ⋆ Φ) y) =
          (Set.Ioc 0 (t - η n)).indicator g₂ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hL_pt s (hsub_tT hs)
    refine ⟨by simpa only [parabolicLapOp_def] using hL_int,
      (hL_int_s.mono_set hsub_tT).congr_fun_ae hL_ae, ?_⟩
    simp_rw [parabolicLapOp_def]; rw [hL_eq, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hsT : s ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem hsT, hL_pt s hsT]
      by_cases hst : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hst]
      · have hnotη : s ∉ Set.Ioc 0 (t - η n) := fun h => hst ⟨h.1, by linarith [h.2, hη_pos n]⟩
        rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hnotη]
    · have hnot : s ∉ Set.Ioc 0 t := fun h => hsT (hsub_tT h)
      rw [Set.indicator_of_notMem hsT, Set.indicator_of_notMem hnot]
  -- Dominated convergence on `volume.restrict (Set.Ioc 0 t)` as `η n ↓ 0`.
  have hF_eq (n : ℕ) :
      ∫ x : E, (parabolicHeatOp d T H (t, x) - parabolicLapOp d (η n) T H (t, x)) * Φ x =
        ∫ s in Set.Ioc 0 t, (g₁ s - (Set.Ioc 0 (t - η n)).indicator g₂ s) := by
    have hsub_mul : (fun x : E =>
        (parabolicHeatOp d T H (t, x) - parabolicLapOp d (η n) T H (t, x)) * Φ x) =
        fun x : E => parabolicHeatOp d T H (t, x) * Φ x -
          parabolicLapOp d (η n) T H (t, x) * Φ x := funext fun _ => sub_mul _ _ _
    rw [hsub_mul, integral_sub hP_all.1 (hL_all n).1, hP_all.2.2, (hL_all n).2.2,
      ← integral_sub hP_all.2.1 (hL_all n).2.1]
  simp_rw [hF_eq]
  have hm_s : Measurable (fun s : ℝ => ∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume) :=
    (hH_sm.eNorm.pow_const p).lintegral_prod_right'
  have hfin_s : ∫⁻ s : ℝ, ∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume ∂volume < ⊤ := by
    rwa [Measure.volume_eq_prod, lintegral_prod _ (hH_sm.eNorm.pow_const p).aemeasurable] at hH_fin
  have hae_fin : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      ∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume < ⊤ :=
    ae_restrict_of_ae (ae_lt_top hm_s hfin_s.ne)
  have hae_ne_t : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), s ≠ t :=
    ae_restrict_of_ae hne_t_ae
  let bound : ℝ → ℝ := fun s => 2 * M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume).toReal + 2 * M
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc 0 t)) := by
    have hint1 : Integrable (fun s : ℝ => (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume).toReal) volume :=
      integrable_toReal_of_lintegral_ne_top hm_s.aemeasurable hfin_s.ne
    exact (hint1.integrableOn.const_mul (2 * M)).add
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
  have hnorm_pair (s : ℝ) (hs_fin : ∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume < ⊤)
      {K : E → ℝ} (hK_bdd : ∀ y, |K y| ≤ M)
      (hK_l1 : ∫⁻ y : E, ‖K y‖ₑ ∂volume ≤ ENNReal.ofReal M) :
      ‖∫ y : E, H (s, y) * K y‖ ≤ M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume).toReal + M := by
    have hle_enn : ∫⁻ y : E, ‖H (s, y) * K y‖ₑ ∂volume ≤
        ENNReal.ofReal M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume) + ENNReal.ofReal M := by
      have hm_lhs : AEMeasurable (fun y : E => ENNReal.ofReal M * ‖H (s, y)‖ₑ ^ p) volume :=
        (((hH_sm.comp_measurable (measurable_const.prodMk measurable_id)).eNorm.pow_const
          p).const_mul _).aemeasurable
      calc ∫⁻ y : E, ‖H (s, y) * K y‖ₑ ∂volume
          ≤ ∫⁻ y : E, (ENNReal.ofReal M * ‖H (s, y)‖ₑ ^ p + ‖K y‖ₑ) ∂volume := by
            refine lintegral_mono fun y => ?_
            rw [eNorm_mul]
            exact mul_le_mul_rpow_add_ennreal hp
              ((Real.eNorm_eq_ofReal_abs (K y)).trans_le (ENNReal.ofReal_le_ofReal (hK_bdd y)))
        _ = (∫⁻ y : E, ENNReal.ofReal M * ‖H (s, y)‖ₑ ^ p ∂volume) +
              (∫⁻ y : E, ‖K y‖ₑ ∂volume) := lintegral_add_left' hm_lhs _
        _ ≤ ENNReal.ofReal M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume) + ENNReal.ofReal M := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact add_le_add le_rfl hK_l1
    have hrhs_ne : ENNReal.ofReal M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume) + ENNReal.ofReal M ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_fin.ne,
        ENNReal.ofReal_ne_top⟩
    have h1 : ‖∫ y : E, H (s, y) * K y‖ ≤ (∫⁻ y : E, ‖H (s, y) * K y‖ₑ ∂volume).toReal := by
      have hne := (hle_enn.trans_lt (lt_top_iff_ne_top.mpr hrhs_ne)).ne
      have h2 := eNorm_integral_le_lintegral_eNorm (μ := volume) (fun y : E => H (s, y) * K y)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hne h2
    refine h1.trans ((ENNReal.toReal_mono hrhs_ne hle_enn).trans_eq ?_)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_fin.ne)
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le]
  refine tendsto_integral_of_dominated_convergence bound
    (fun n => (hP_all.2.1.sub (hL_all n).2.1).aestronglyMeasurable) hbound_int ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne_t, hae_fin] with s hs hne hs_fin
    have hu : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hne)
    obtain ⟨_, _, _, _, hbd, hl1_1, hl1_2, _⟩ := hconv hu
    have h1 : ‖g₁ s‖ ≤ M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume).toReal + M :=
      hnorm_pair s hs_fin (fun y => (hbd y).1) hl1_1
    have h2 : ‖(Set.Ioc 0 (t - η n)).indicator g₂ s‖ ≤
        M * (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume).toReal + M := by
      by_cases hmem : s ∈ Set.Ioc 0 (t - η n)
      · rw [Set.indicator_of_mem hmem]
        exact hnorm_pair s hs_fin (fun y => (hbd y).2.1) hl1_2
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        have hnn : 0 ≤ (∫⁻ y : E, ‖H (s, y)‖ₑ ^ p ∂volume).toReal := ENNReal.toReal_nonneg
        nlinarith
    exact (norm_sub_le _ _).trans (by dsimp only [bound]; linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne_t, hae_fin] with s hs hne hs_fin
    have hu : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hne)
    obtain ⟨hsub_eq, h1_int, h2_int, _, hbd, _, _, _⟩ := hconv hu
    have hH_s_am : AEStronglyMeasurable (fun y : E => H (s, y)) volume :=
      (hH_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hi1 : Integrable (fun y : E => H (s, y) * (heatKernel (t - s) ⋆ Φ) y) volume :=
      integrable_mul_of_lintegral_rpow_lt_top₁ hp hH_s_am hs_fin h1_int (fun y => (hbd y).1)
    have hi2 : Integrable (fun y : E => H (s, y) * (Δ (heatKernel (t - s) : E → ℝ) ⋆ Φ) y) volume :=
      integrable_mul_of_lintegral_rpow_lt_top₁ hp hH_s_am hs_fin h2_int (fun y => (hbd y).2.1)
    have hev : ∀ᶠ n in atTop, η n < t - s := hη_lim.eventually (Iio_mem_nhds hu)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
    have hmem : s ∈ Set.Ioc 0 (t - η n) := ⟨hs.1, by linarith⟩
    dsimp only
    rw [Set.indicator_of_mem hmem]
    dsimp only [g₁, g₂, g₃]
    symm
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only; rw [← mul_sub, hsub_eq y]

/-- Helper: joint `StronglyMeasurable` space-time convolution on `Ω × (ℝ × ℝ^d)` by a measurable
kernel `K`. -/
private lemma stronglyMeasurable_spacetimeConv {Ω : Type*} [MeasurableSpace Ω]
    {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    {F : Ω → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : StronglyMeasurable (fun q : Ω × (ℝ × EuclideanSpace ℝ (Fin d)) => F q.1 q.2)) :
    StronglyMeasurable (fun q : Ω × (ℝ × EuclideanSpace ℝ (Fin d)) => (K ⋆ F q.1) q.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hker : StronglyMeasurable (fun q : (Ω × (ℝ × E)) × (ℝ × E) =>
      K q.2 * F q.1.1 (q.1.2 - q.2)) :=
    (hK.comp measurable_snd).stronglyMeasurable.mul
      (hF.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  have hrew : (fun q : Ω × (ℝ × E) => (K ⋆ F q.1) q.2) =
      fun q : Ω × (ℝ × E) => ∫ y : ℝ × E, K y * F q.1 (q.2 - y) := by
    ext q; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rfl
  rw [hrew]
  exact hker.integral_prod_right' (ν := (volume : Measure (ℝ × E)))

/-- **Deterministic parabolic mild `L^p` regularity and exact test-function pairing**:
for any `p ≥ 2`, `0 < δ ≤ 1`, `T > 0`, there is a purely deterministic constant `C(d, p, T) > 0`
such that for any jointly measurable `F ∈ L^p(P × (0, T] × ℝ^d)`, there exists a jointly
`StronglyMeasurable` field `g` satisfying the `L^p` a priori bound and the exact parabolic-Bessel
test-function pairing identity for a.e. `t ∈ (0, T]`, every `ε > 0`, every `ψ ∈ C_c²(ℝ^d)`, and
`P`-a.e. `ω`. -/
theorem exists_deterministicMild_lp_and_pairing (d : ℕ) {T : ℝ≥0} {p δ : ℝ}
    (hT : 0 < T) (hp : 2 ≤ p) (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
        {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ},
        AEStronglyMeasurable
          (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
          (nnvolume.prod (P.prod volume)) →
        (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) →
        ∃ g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ,
          StronglyMeasurable
            (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2) ∧
          (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
            ENNReal.ofReal C *
              ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
                ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P) ∧
          ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
            ∀ {ε : ℝ}, 0 < ε → ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ},
              ContDiff ℝ 2 ψ → HasCompactSupport ψ →
              ∀ᵐ ω ∂P,
                ∫ x : EuclideanSpace ℝ (Fin d), g t ω x *
                    (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ)
                      else heatKernel ε ⋆ ψ) x =
                  ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : EuclideanSpace ℝ (Fin d),
                    F r ω y *
                      (if δ < 1 then
                        besselDualityKernel (1 + δ) ⋆
                          (heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ fun z => 2 * ψ z - Δ ψ z)
                      else heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ fun z => ψ z - Δ ψ z) y)
                    ∂nnvolume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  obtain ⟨C_CZ, hC_CZ_pos, hCZ⟩ := exists_lintegral_parabolicLapOp_rpow_le d hp
  set C : ℝ := 2 ^ p * ((T : ℝ) ^ p + (C_CZ : ℝ)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ 2 ^ p * ((T : ℝ) ^ p + (C_CZ : ℝ)) := by positivity
    linarith
  refine ⟨C, hC_pos, fun {Ω mΩ P} _ {F} hF_am hF_fin => ?_⟩
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  -- Replace `F` by a jointly `StronglyMeasurable` representative `F'` extended by `0`.
  let F' : ℝ≥0 × Ω × E → ℝ := hF_am.mk _
  have hF'_sm : StronglyMeasurable F' := hF_am.stronglyMeasurable_mk
  have hF'_ae : (fun q : ℝ≥0 × Ω × E => F q.1 q.2.1 q.2.2) =ᵐ[nnvolume.prod (P.prod volume)] F' :=
    hF_am.ae_eq_mk
  let H : Ω → ℝ × E → ℝ := fun ω z =>
    (Set.Ioc (0 : ℝ) (T : ℝ)).indicator (fun s => F' (s.toNNReal, ω, z.2)) z.1
  have hH_sm_joint : StronglyMeasurable (fun q : Ω × (ℝ × E) => H q.1 q.2) :=
    (hF'_sm.comp_measurable
      (((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).indicator
      (measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd))
  have hH_sm (ω : Ω) : StronglyMeasurable (H ω) :=
    hH_sm_joint.comp_measurable (measurable_const.prodMk measurable_id)
  have hH_supp (ω : Ω) (s : ℝ) (y : E) (hs : s ∉ Set.Ioc (0 : ℝ) (T : ℝ)) : H ω (s, y) = 0 :=
    Set.indicator_of_notMem hs _
  -- Exact identity between `‖H ω‖_{L^p}^p` and `‖F · ω ·‖_{L^p}^p`.
  have hH_lp_eq_ω (ω : Ω) :
      ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume =
        ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E, ‖F' (r, ω, y)‖ₑ ^ p ∂volume ∂nnvolume := by
    rw [Measure.volume_eq_prod, lintegral_prod _ ((hH_sm ω).eNorm.pow_const p).aemeasurable]
    have hrew : ∀ s : ℝ, (∫⁻ y : E, ‖H ω (s, y)‖ₑ ^ p ∂volume) =
        (Set.Ioc (0 : ℝ) (T : ℝ)).indicator
          (fun s => ∫⁻ y : E, ‖F' (s.toNNReal, ω, y)‖ₑ ^ p ∂volume) s := fun s => by
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) (T : ℝ)
      · rw [Set.indicator_of_mem hs]
        exact lintegral_congr fun y => by simp only [H, Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        have h0 : ∀ y : E, ‖H ω (s, y)‖ₑ ^ p = 0 := fun y => by
          rw [hH_supp ω s y hs, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
        simp [h0]
    simp_rw [hrew, lintegral_indicator measurableSet_Ioc]
    have hm_r : Measurable (fun s : ℝ => ∫⁻ y : E, ‖F' (s.toNNReal, ω, y)‖ₑ ^ p ∂volume) :=
      ((hF'_sm.comp_measurable ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))).eNorm.pow_const p).lintegral_prod_right'
    have hpush := lintegral_Ioc_nnvolume_eq_volume (a := (0 : ℝ≥0)) (b := T) hm_r
    simpa only [NNReal.coe_zero, Real.toNNReal_coe] using hpush.symm
  have hF'_ae_ω : ∀ᵐ ω ∂P, ∀ᵐ r ∂μT, ∀ᵐ y : E ∂volume, F r ω y = F' (r, ω, y) := by
    have h3 : ∀ᵐ q : ℝ≥0 × (Ω × E) ∂(μT.prod (P.prod volume)), F q.1 q.2.1 q.2.2 = F' q :=
      MeasureTheory.ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hF'_ae
    have h4 : ∀ᵐ q : (Ω × E) × ℝ≥0 ∂((P.prod volume).prod μT),
        F q.2 q.1.1 q.1.2 = F' (q.2, q.1) :=
      (Measure.measurePreserving_swap (μ := P.prod volume) (ν := μT)).quasiMeasurePreserving.ae h3
    have hmp : MeasurePreserving (fun p' : Ω × (ℝ≥0 × E) => ((p'.1, p'.2.2), p'.2.1))
        (P.prod (μT.prod volume)) ((P.prod volume).prod μT) :=
      (MeasureTheory.measurePreserving_prodAssoc P volume μT).symm.comp
        ((MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := μT) (ν := volume)))
    exact (Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h4)).mono fun ω hω =>
      Measure.ae_ae_of_ae_prod hω
  have hH_lp_eq_int :
      ∫⁻ ω, ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume ∂P =
        ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E, ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    simp_rw [hH_lp_eq_ω]
    refine lintegral_congr_ae (hF'_ae_ω.mono fun ω hω => ?_)
    refine lintegral_congr_ae (hω.mono fun r hr => ?_)
    exact lintegral_congr_ae (hr.mono fun y hy => by dsimp only; rw [← hy])
  have hH_fin_int : ∫⁻ ω, ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume ∂P < ⊤ := by rwa [hH_lp_eq_int]
  have hH_ae_fin : ∀ᵐ ω ∂P, ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume < ⊤ :=
    ae_lt_top (hH_sm_joint.eNorm.pow_const p).lintegral_prod_right' hH_fin_int.ne
  have hH_ae_memLp : ∀ᵐ ω ∂P, MemLp (H ω) q volume := hH_ae_fin.mono fun ω hω => by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hH_sm ω).aestronglyMeasurable,
      hqtoReal]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hω.ne
  -- Sequence `η n = T / (n + 1)` and regularized operators `D n ω z = (P_T - L_{η n, T}) (H ω) z`.
  let η : ℕ → ℝ := fun n => (T : ℝ) / ((n : ℝ) + 1)
  have hη_pos : ∀ n, 0 < η n := fun n => div_pos hT_pos (by positivity)
  have hηT : ∀ n, η n ≤ (T : ℝ) := fun n =>
    div_le_self hT_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    simpa only [η] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let D : ℕ → Ω × (ℝ × E) → ℝ := fun n q =>
    parabolicHeatOp d (T : ℝ) (H q.1) q.2 - parabolicLapOp d (η n) (T : ℝ) (H q.1) q.2
  have hD_sm (n : ℕ) : StronglyMeasurable (D n) :=
    (stronglyMeasurable_spacetimeConv (measurable_parabolicHeatKernel d (T : ℝ)) hH_sm_joint).sub
      (stronglyMeasurable_spacetimeConv (measurable_parabolicLapKernel d (η n) (T : ℝ)) hH_sm_joint)
  -- Uniform `L^p` bound for `D n` and for pairwise differences `D m - D n`.
  have hD_lp_ω (n : ℕ) {ω : Ω} (hω : MemLp (H ω) q volume) :
      ∫⁻ z : ℝ × E, ‖D n (ω, z)‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C * ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume := by
    have hP_bd := lintegral_parabolicHeatOp_rpow_le (d := d) hT_pos.le hp1
      (hH_sm ω).aestronglyMeasurable
    have hL_bd := hCZ (hη_pos n) (hηT n) hω
    have hm1 : AEMeasurable (fun z : ℝ × E => ‖parabolicHeatOp d (T : ℝ) (H ω) z‖ₑ ^ p) volume :=
      (aestronglyMeasurable_parabolicHeatOp hT_pos.le
        (hH_sm ω).aestronglyMeasurable).eNorm.pow_const p
    calc ∫⁻ z : ℝ × E, ‖D n (ω, z)‖ₑ ^ p ∂volume
        ≤ ∫⁻ z : ℝ × E, ENNReal.ofReal (2 ^ p) *
            (‖parabolicHeatOp d (T : ℝ) (H ω) z‖ₑ ^ p +
              ‖parabolicLapOp d (η n) (T : ℝ) (H ω) z‖ₑ ^ p) ∂volume := by
          refine lintegral_mono fun z => ?_
          have hconv := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
            ‖parabolicHeatOp d (T : ℝ) (H ω) z‖ₑ ‖parabolicLapOp d (η n) (T : ℝ) (H ω) z‖ₑ hp0.le
          simpa only [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat] using
            (ENNReal.rpow_le_rpow eNorm_sub_le hp0.le).trans hconv
      _ = ENNReal.ofReal (2 ^ p) *
            ((∫⁻ z : ℝ × E, ‖parabolicHeatOp d (T : ℝ) (H ω) z‖ₑ ^ p ∂volume) +
              (∫⁻ z : ℝ × E, ‖parabolicLapOp d (η n) (T : ℝ) (H ω) z‖ₑ ^ p ∂volume)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm1]
      _ ≤ ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal ((T : ℝ) ^ p) * (∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume) +
              (C_CZ : ℝ≥0∞) * (∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume)) :=
          mul_le_mul_right (add_le_add hP_bd hL_bd) _
      _ = ENNReal.ofReal (2 ^ p * ((T : ℝ) ^ p + (C_CZ : ℝ))) *
            (∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume) := by
          rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_add (by positivity) C_CZ.coe_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal C * ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)) _
  have hD_memLp (n : ℕ) : MemLp (D n) q (P.prod volume) := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hD_sm n).aestronglyMeasurable,
      hqtoReal, lintegral_prod _ ((hD_sm n).eNorm.pow_const p).aemeasurable]
    have hle : ∫⁻ ω, ∫⁻ z : ℝ × E, ‖D n (ω, z)‖ₑ ^ p ∂volume ∂P ≤
        ENNReal.ofReal C * ∫⁻ ω, ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hH_ae_memLp.mono fun ω hω => hD_lp_ω n hω)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_fin_int)).ne
  -- Show `(D n)` is Cauchy in `L^p(P × volume)` via dominated convergence.
  let tail : ℕ → Ω → ℝ≥0∞ := fun N ω =>
    ⨆ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
      ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume
  have htail_meas (N : ℕ) : Measurable (tail N) := by
    refine Measurable.iSup fun m => Measurable.iSup fun _ => Measurable.iSup fun n =>
      Measurable.iSup fun _ => ?_
    exact (((hD_sm m).sub (hD_sm n)).eNorm.pow_const p).lintegral_prod_right'
  have htail_bd (N : ℕ) : tail N ≤ᵐ[P]
      fun ω => ENNReal.ofReal (2 ^ p * (2 * C)) * ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume := by
    filter_upwards [hH_ae_memLp] with ω hω
    refine iSup₂_le fun m _ => iSup₂_le fun n _ => ?_
    have hm1 : AEMeasurable (fun z : ℝ × E => ‖D m (ω, z)‖ₑ ^ p) volume :=
      (((hD_sm m).comp_measurable (measurable_const.prodMk measurable_id)).eNorm.pow_const
        p).aemeasurable
    calc ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume
        ≤ ∫⁻ z : ℝ × E, ENNReal.ofReal (2 ^ p) *
            (‖D m (ω, z)‖ₑ ^ p + ‖D n (ω, z)‖ₑ ^ p) ∂volume := by
          refine lintegral_mono fun z => ?_
          have hconv := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
            ‖D m (ω, z)‖ₑ ‖D n (ω, z)‖ₑ hp0.le
          simpa only [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat] using
            (ENNReal.rpow_le_rpow eNorm_sub_le hp0.le).trans hconv
      _ = ENNReal.ofReal (2 ^ p) *
            ((∫⁻ z : ℝ × E, ‖D m (ω, z)‖ₑ ^ p ∂volume) +
              (∫⁻ z : ℝ × E, ‖D n (ω, z)‖ₑ ^ p ∂volume)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm1]
      _ ≤ ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal C * (∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume) +
              ENNReal.ofReal C * (∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume)) :=
          mul_le_mul_right (add_le_add (hD_lp_ω m hω) (hD_lp_ω n hω)) _
      _ = ENNReal.ofReal (2 ^ p * (2 * C)) * ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume := by
          rw [← add_mul, ← ENNReal.ofReal_add hC_pos.le hC_pos.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), show C + C = 2 * C by ring]
  have htail_lim : ∀ᵐ ω ∂P, Tendsto (fun N => tail N ω) atTop (𝓝 0) := by
    filter_upwards [hH_ae_memLp] with ω hω
    obtain ⟨G, _, hG_lim⟩ :=
      exists_tendsto_eLpNorm_parabolicLapOp d hp hω hη_pos hηT hη_lim
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    have hδ_pos : 0 < (ε / ENNReal.ofReal (2 ^ p)) ^ (1 / p) :=
      ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top) (by positivity)
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hG_lim _ hδ_pos
    refine ⟨N, fun k hk => iSup₂_le fun m hm => iSup₂_le fun n hn => ?_⟩
    have hsub_eq : ∀ z : ℝ × E, D m (ω, z) - D n (ω, z) =
        (parabolicLapOp d (η n) (T : ℝ) (H ω) z - G z) -
          (parabolicLapOp d (η m) (T : ℝ) (H ω) z - G z) := fun z => by
      dsimp only [D]; ring
    have h_eLp_le : eLpNorm (fun z : ℝ × E => D m (ω, z) - D n (ω, z)) q volume ≤
        eLpNorm (parabolicLapOp d (η n) (T : ℝ) (H ω) - G) q volume +
          eLpNorm (parabolicLapOp d (η m) (T : ℝ) (H ω) - G) q volume :=
      (eLpNorm_congr_ae (.of_forall hsub_eq)).le.trans (eLpNorm_sub_le hq1)
    have h_eLp_bd : eLpNorm (fun z : ℝ × E => D m (ω, z) - D n (ω, z)) q volume ≤
        2 * (ε / ENNReal.ofReal (2 ^ p)) ^ (1 / p) :=
      h_eLp_le.trans ((add_le_add (hN n (hk.trans hn)) (hN m (hk.trans hm))).trans_eq
        (two_mul _).symm)
    have hrew_int : ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume =
        (eLpNorm (fun z : ℝ × E => D m (ω, z) - D n (ω, z)) q volume) ^ p := by
      have hsm_diff : AEStronglyMeasurable (fun z : ℝ × E => D m (ω, z) - D n (ω, z)) volume :=
        (((hD_sm m).sub (hD_sm n)).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hsm_diff, hqtoReal, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hrew_int]
    calc (eLpNorm (fun z : ℝ × E => D m (ω, z) - D n (ω, z)) q volume) ^ p
        ≤ (2 * (ε / ENNReal.ofReal (2 ^ p)) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow h_eLp_bd hp0.le
      _ = (2 : ℝ≥0∞) ^ p * (ε / ENNReal.ofReal (2 ^ p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ = ENNReal.ofReal (2 ^ p) * (ε / ENNReal.ofReal (2 ^ p)) := by
          rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      _ ≤ ε := ENNReal.mul_div_le
  have hbound_fin :
      ∫⁻ ω, ENNReal.ofReal (2 ^ p * (2 * C)) * ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume ∂P ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_fin_int).ne
  have htail_int_lim : Tendsto (fun N => ∫⁻ ω, tail N ω ∂P) atTop (𝓝 0) :=
    tendsto_lintegral_of_dominated_convergence_ae (fun N => (htail_meas N).aemeasurable)
      htail_bd hbound_fin htail_lim
  -- Construct the `Lp` limit `gLp` of `D n` on `P × volume`.
  have hFact : Fact (1 ≤ q) := ⟨hq1⟩
  let DLp : ℕ → Lp ℝ q (P.prod volume) := fun n => (hD_memLp n).toLp (D n)
  have hDLp_cauchy : CauchySeq DLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hεp_pos : 0 < ENNReal.ofReal (ε ^ p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε p)
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 htail_int_lim _ (ENNReal.half_pos hεp_pos.ne')
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle_int : ∫⁻ ω, ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume ∂P ≤
        ENNReal.ofReal (ε ^ p) / 2 := by
      refine (lintegral_mono fun ω => ?_).trans (hN N le_rfl)
      exact le_iSup₂_of_le m hm (le_iSup₂_of_le n hn le_rfl)
    have hlt_int : ∫⁻ ω, ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume ∂P <
        ENNReal.ofReal (ε ^ p) :=
      hle_int.trans_lt (ENNReal.half_lt_self hεp_pos.ne' ENNReal.ofReal_ne_top)
    have hdist_eq : edist (DLp m) (DLp n) =
        (∫⁻ ω, ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume ∂P) ^ (1 / p) := by
      rw [Lp.edist_def]
      have hae : (DLp m : Ω × (ℝ × E) → ℝ) - (DLp n : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod volume]
          D m - D n := ((hD_memLp m).coeFn_toLp).sub ((hD_memLp n).coeFn_toLp)
      rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        ((hD_sm m).sub (hD_sm n)).aestronglyMeasurable, hqtoReal,
        lintegral_prod _ (((hD_sm m).sub (hD_sm n)).eNorm.pow_const p).aemeasurable]
      rfl
    have hed : edist (DLp m) (DLp n) < ENNReal.ofReal ε := by
      rw [hdist_eq]
      calc (∫⁻ ω, ∫⁻ z : ℝ × E, ‖D m (ω, z) - D n (ω, z)‖ₑ ^ p ∂volume ∂P) ^ (1 / p)
          < (ENNReal.ofReal (ε ^ p)) ^ (1 / p) :=
            ENNReal.rpow_lt_rpow hlt_int (by positivity)
        _ = ENNReal.ofReal ((ε ^ p) ^ (1 / p)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
        _ = ENNReal.ofReal ε := by
            rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [← ENNReal.ofReal_lt_ofReal_iff hε, ← edist_dist]
    exact hed
  obtain ⟨gLp, hgLp_lim⟩ := cauchySeq_tendsto_of_complete hDLp_cauchy
  let gRaw : Ω × (ℝ × E) → ℝ := (Lp.aestronglyMeasurable gLp).mk gLp
  have hgRaw_sm : StronglyMeasurable gRaw := (Lp.aestronglyMeasurable gLp).stronglyMeasurable_mk
  have hgRaw_ae : (gLp : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod volume] gRaw :=
    (Lp.aestronglyMeasurable gLp).ae_eq_mk
  let g : ℝ≥0 → Ω → E → ℝ := fun t ω x => gRaw (ω, ((t : ℝ), x))
  have hg_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω × E => g q.1 q.2.1 q.2.2) :=
    hgRaw_sm.comp_measurable
      ((measurable_fst.comp measurable_snd).prodMk
        ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))
  -- Convergence of `∫⁻ ω, ∫⁻ z, ‖D n (ω, z) - gRaw (ω, z)‖ₑ ^ p → 0`.
  have hDg_lim : Tendsto (fun n : ℕ =>
      ∫⁻ ω, ∫⁻ z : ℝ × E, ‖D n (ω, z) - gRaw (ω, z)‖ₑ ^ p ∂volume ∂P) atTop (𝓝 0) := by
    have hed_lim : Tendsto (fun n : ℕ => edist (DLp n) gLp) atTop (𝓝 0) := by
      have hd := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_dist_tendsto_zero.1 hgLp_lim)
      simpa only [Function.comp_def, ← edist_dist, ENNReal.ofReal_zero] using hd
    have hpow_lim : Tendsto (fun n : ℕ => (edist (DLp n) gLp) ^ p) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] using
        (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hed_lim
    refine hpow_lim.congr fun n => ?_
    rw [Lp.edist_def]
    have hae : (DLp n : Ω × (ℝ × E) → ℝ) - (gLp : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod volume]
        D n - gRaw := ((hD_memLp n).coeFn_toLp).sub hgRaw_ae
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
      ((hD_sm n).sub hgRaw_sm).aestronglyMeasurable, hqtoReal, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      lintegral_prod _ (((hD_sm n).sub hgRaw_sm).eNorm.pow_const p).aemeasurable]
    rfl
  -- `L^p` bound for `g` on `(0, T]`.
  have hgRaw_lp_le : ∫⁻ ω, ∫⁻ z : ℝ × E, ‖gRaw (ω, z)‖ₑ ^ p ∂volume ∂P ≤
      ENNReal.ofReal C * ∫⁻ ω, ∫⁻ z : ℝ × E, ‖H ω z‖ₑ ^ p ∂volume ∂P := by
    have hnorm_lim : Tendsto (fun n : ℕ => (‖DLp n‖ₑ : ℝ≥0∞) ^ p) atTop (𝓝 ((‖gLp‖ₑ : ℝ≥0∞) ^ p)) :=
      (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
        (continuous_eNorm.continuousAt.tendsto.comp hgLp_lim)
    have hnorm_eq_n (n : ℕ) : (‖DLp n‖ₑ : ℝ≥0∞) ^ p =
        ∫⁻ ω, ∫⁻ z : ℝ × E, ‖D n (ω, z)‖ₑ ^ p ∂volume ∂P := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (hD_memLp n).coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hD_sm n).aestronglyMeasurable,
        hqtoReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        lintegral_prod _ ((hD_sm n).eNorm.pow_const p).aemeasurable]
    have hnorm_eq_g : (‖gLp‖ₑ : ℝ≥0∞) ^ p =
        ∫⁻ ω, ∫⁻ z : ℝ × E, ‖gRaw (ω, z)‖ₑ ^ p ∂volume ∂P := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hgRaw_ae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hgRaw_sm.aestronglyMeasurable,
        hqtoReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        lintegral_prod _ (hgRaw_sm.eNorm.pow_const p).aemeasurable]
    rw [← hnorm_eq_g]
    refine le_of_tendsto hnorm_lim (.of_forall fun n => ?_)
    rw [hnorm_eq_n n, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hH_ae_memLp.mono fun ω hω => hD_lp_ω n hω)
  have hg_lp_bd :
      ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
        ENNReal.ofReal C *
          ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E, ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    rw [← hH_lp_eq_int]
    refine le_trans (lintegral_mono fun ω => ?_) hgRaw_lp_le
    have hm_s : Measurable (fun s : ℝ => ∫⁻ x : E, ‖gRaw (ω, (s, x))‖ₑ ^ p ∂volume) :=
      ((hgRaw_sm.comp_measurable (measurable_const.prodMk measurable_id)).eNorm.pow_const
        p).lintegral_prod_right'
    have hpush := lintegral_Ioc_nnvolume_eq_volume (a := (0 : ℝ≥0)) (b := T) hm_s
    rw [NNReal.coe_zero] at hpush
    calc ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume
        = ∫⁻ s in Set.Ioc (0 : ℝ) (T : ℝ), ∫⁻ x : E, ‖gRaw (ω, (s, x))‖ₑ ^ p ∂volume ∂volume :=
          hpush
      _ ≤ ∫⁻ s : ℝ, ∫⁻ x : E, ‖gRaw (ω, (s, x))‖ₑ ^ p ∂volume ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z : ℝ × E, ‖gRaw (ω, z)‖ₑ ^ p ∂volume := by
          rw [Measure.volume_eq_prod]
          exact (lintegral_prod (fun z : ℝ × E => ‖gRaw (ω, z)‖ₑ ^ p)
            ((hgRaw_sm.comp_measurable (measurable_const.prodMk measurable_id)).eNorm.pow_const
              p).aemeasurable).symm
  -- Extract a fast subsequence `k ↦ n k` so that `L^p(P × E)` convergence holds for `μT`-a.e. `t`.
  have hDg_Ioc_lim : Tendsto (fun n : ℕ =>
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ ω, ∫⁻ x : E,
        ‖D n (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P ∂nnvolume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDg_lim
      (fun _ => bot_le) (fun n => ?_)
    have hm_prod : Measurable (fun q : ℝ≥0 × Ω =>
        ∫⁻ x : E, ‖D n (q.2, ((q.1 : ℝ), x)) - g q.1 q.2 x‖ₑ ^ p ∂volume) :=
      ((((hD_sm n).sub hgRaw_sm).comp_measurable
        ((measurable_snd.comp measurable_fst).prodMk
          ((NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd))).eNorm.pow_const p).lintegral_prod_right'
    rw [lintegral_lintegral_swap hm_prod.aemeasurable]
    refine lintegral_mono fun ω => ?_
    have hm_s : Measurable (fun s : ℝ => ∫⁻ x : E, ‖D n (ω, (s, x)) - gRaw (ω, (s, x))‖ₑ ^ p
        ∂volume) :=
      ((((hD_sm n).sub hgRaw_sm).comp_measurable
        (measurable_const.prodMk measurable_id)).eNorm.pow_const p).lintegral_prod_right'
    have hpush := lintegral_Ioc_nnvolume_eq_volume (a := (0 : ℝ≥0)) (b := T) hm_s
    rw [NNReal.coe_zero] at hpush
    calc ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖D n (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p
            ∂volume ∂nnvolume
        = ∫⁻ s in Set.Ioc (0 : ℝ) (T : ℝ), ∫⁻ x : E, ‖D n (ω, (s, x)) - gRaw (ω, (s, x))‖ₑ ^ p
            ∂volume ∂volume := hpush
      _ ≤ ∫⁻ s : ℝ, ∫⁻ x : E, ‖D n (ω, (s, x)) - gRaw (ω, (s, x))‖ₑ ^ p ∂volume ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z : ℝ × E, ‖D n (ω, z) - gRaw (ω, z)‖ₑ ^ p ∂volume := by
          rw [Measure.volume_eq_prod]
          exact (lintegral_prod (fun z : ℝ × E => ‖D n (ω, z) - gRaw (ω, z)‖ₑ ^ p)
            ((((hD_sm n).sub hgRaw_sm).comp_measurable
              (measurable_const.prodMk measurable_id)).eNorm.pow_const p).aemeasurable).symm
  have hsub_ex : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ ω, ∫⁻ x : E,
        ‖D N (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P ∂nnvolume < (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.pow_pos (by simp) k
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hDg_Ioc_lim _ (ENNReal.half_pos hpos.ne'))
    refine ⟨max N k, le_max_right N k, (hN (max N k) (le_max_left N k)).trans_lt
      (ENNReal.half_lt_self hpos.ne' (ENNReal.pow_ne_top (by simp)))⟩
  choose ns hns_ge hns_lt using hsub_ex
  have hns_top : Tendsto ns atTop atTop := tendsto_atTop_mono hns_ge tendsto_id
  have hη_sub_lim : Tendsto (fun k => η (ns k)) atTop (𝓝 0) := hη_lim.comp hns_top
  -- Simultaneous `μT`-a.e. conditions on `t`: `t ∈ Ioc 0 T`, `g t` in `L^p(P × E)`, and `D (ns k)`
  -- converges to `g t` in `L^p(P × E)`.
  have ht_sum_fin : ∀ᵐ (t : ℝ≥0) ∂μT, ∑' k : ℕ, ∫⁻ ω, ∫⁻ x : E,
      ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P < ⊤ := by
    have hm_k (k : ℕ) : Measurable (fun t : ℝ≥0 => ∫⁻ ω, ∫⁻ x : E,
        ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) :=
      (((((hD_sm (ns k)).sub hgRaw_sm).comp_measurable
        ((measurable_snd.comp measurable_fst).prodMk
          ((NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd))).eNorm.pow_const p).lintegral_prod_right').lintegral_prod_right'
    have htot : ∫⁻ t : ℝ≥0, (∑' k : ℕ, ∫⁻ ω, ∫⁻ x : E,
        ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) ∂μT < ⊤ := by
      rw [lintegral_tsum (fun k => (hm_k k).aemeasurable)]
      refine (tsum_le_tsum fun k => (hns_lt k).le).trans_lt ?_
      rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num)
    exact ae_lt_top (Measurable.tsum hm_k) htot.ne
  have ht_g_fin : ∀ᵐ (t : ℝ≥0) ∂μT, ∫⁻ ω, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂P < ⊤ := by
    have hm_pair : Measurable (fun q : ℝ≥0 × Ω => ∫⁻ x : E, ‖g q.1 q.2 x‖ₑ ^ p ∂volume) :=
      ((hg_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const
          p).lintegral_prod_right'
    have hfin : ∫⁻ t : ℝ≥0, ∫⁻ ω, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂P ∂μT < ⊤ := by
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      exact hg_lp_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_fin)
    exact ae_lt_top hm_pair.lintegral_prod_right' hfin.ne
  refine ⟨g, hg_sm, hg_lp_bd, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ht_sum_fin, ht_g_fin] with t ht ht_sum ht_g
  have ht_real : (t : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) :=
    ⟨NNReal.coe_pos.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩
  have ht_lim : Tendsto (fun k : ℕ => ∫⁻ ω, ∫⁻ x : E,
      ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht_sum.ne
  intro ε hε ψ hψ hcψ
  let Φ : E → ℝ := if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ
  let Ψ : ℝ → E → ℝ := fun u =>
    if δ < 1 then
      besselDualityKernel (1 + δ) ⋆ (heatKernel (u + ε) ⋆ fun y => 2 * ψ y - Δ ψ y)
    else heatKernel (u + ε) ⋆ fun y => ψ y - Δ ψ y
  obtain ⟨hΦ_int, ⟨M₀, hM₀_pos, hΦ_bdd, hΦ_l1⟩, _, _, _⟩ :=
    testPhi_conv_identities_and_bounds (d := d) hδ0 hε hψ hcψ
  -- `L²(P)` convergence of the test-function pairing `∫ D (ns k) * Φ → ∫ g t * Φ`.
  have hpair_l2 : Tendsto (fun k : ℕ => ∫⁻ ω,
      ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ) ∂P)
      atTop (𝓝 0) := by
    have hg_ω_fin : ∀ᵐ ω ∂P, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume < ⊤ :=
      ae_lt_top ((hg_sm.comp_measurable (measurable_const.prodMk measurable_id)).eNorm.pow_const
        p).lintegral_prod_right' ht_g.ne
    have hdiff_ω_fin (k : ℕ) : ∀ᵐ ω ∂P,
        ∫⁻ x : E, ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume < ⊤ := by
      have hfin_k : ∫⁻ ω, ∫⁻ x : E, ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P < ⊤ :=
        (le_tsum (f := fun j => ∫⁻ ω, ∫⁻ x : E,
          ‖D (ns j) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) k).trans_lt ht_sum
      exact ae_lt_top ((((hD_sm (ns k)).sub hgRaw_sm).comp_measurable
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).eNorm.pow_const
          p).lintegral_prod_right' hfin_k.ne
    have hupper (k : ℕ) :
        ∫⁻ ω, ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^
            (2 : ℝ) ∂P ≤
          (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) *
            ((∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal M₀ *
              ∫⁻ ω, ∫⁻ x : E, ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) ^
            (2 / p) := by
      have hsub_ae : ∀ᵐ ω ∂P,
          (∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x) =
            ∫ x : E, (D (ns k) (ω, ((t : ℝ), x)) - g t ω x) * Φ x := by
        filter_upwards [hg_ω_fin, hdiff_ω_fin k] with ω hωg hωd
        have hsm_g : AEStronglyMeasurable (fun x : E => g t ω x) volume :=
          (hg_sm.comp_measurable (measurable_const.prodMk (measurable_const.prodMk
            measurable_id))).aestronglyMeasurable
        have hsm_d : AEStronglyMeasurable (fun x : E => D (ns k) (ω, ((t : ℝ), x)) - g t ω x)
            volume :=
          (((hD_sm (ns k)).sub hgRaw_sm).comp_measurable
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        have hi_g : Integrable (fun x : E => g t ω x * Φ x) volume :=
          integrable_mul_of_lintegral_rpow_lt_top₁ hp1 hsm_g hωg hΦ_int hΦ_bdd
        have hi_d : Integrable (fun x : E => (D (ns k) (ω, ((t : ℝ), x)) - g t ω x) * Φ x) volume :=
          integrable_mul_of_lintegral_rpow_lt_top₁ hp1 hsm_d hωd hΦ_int hΦ_bdd
        have hi_D : Integrable (fun x : E => D (ns k) (ω, ((t : ℝ), x)) * Φ x) volume :=
          (hi_d.add hi_g).congr (.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
        rw [← integral_sub hi_D hi_g]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
      rw [lintegral_congr_ae (hsub_ae.mono fun ω hω => by rw [hω])]
      exact lintegral_enorm_integral_mul_sq_le hp hΦ_int hΦ_bdd
        (((hD_sm (ns k)).sub hgRaw_sm).comp_measurable
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hupper
    have hIΦ_ne : ∫⁻ x : E, ‖Φ x‖ₑ ∂volume ≠ ⊤ := hΦ_int.hasFiniteIntegral.ne
    have hpow_ne : (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) hIΦ_ne
    have hcoeff_ne : (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal M₀ ≠ ⊤ :=
      ENNReal.mul_ne_top hpow_ne ENNReal.ofReal_ne_top
    have h1 : Tendsto (fun k : ℕ =>
        (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal M₀ *
          ∫⁻ ω, ∫⁻ x : E, ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero] using (ENNReal.Tendsto.const_mul ht_lim (Or.inr hcoeff_ne))
    have h2 : Tendsto (fun k : ℕ =>
        ((∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal M₀ *
          ∫⁻ ω, ∫⁻ x : E, ‖D (ns k) (ω, ((t : ℝ), x)) - g t ω x‖ₑ ^ p ∂volume ∂P) ^ (2 / p))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (show 0 < 2 / p by positivity)] using
        (ENNReal.continuous_rpow_const (y := 2 / p)).continuousAt.tendsto.comp h1
    simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h2 (Or.inr hIΦ_ne))
  -- Pointwise limit as `k → ∞` for `P`-a.e. `ω`, then Fatou identifies the limit with `∫ g t * Φ`.
  have hpt_lim : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x)
      atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∫ y : E, F r ω y * Ψ ((t : ℝ) - (r : ℝ)) y) ∂nnvolume)) := by
    filter_upwards [hH_ae_fin, hF'_ae_ω] with ω hω_fin hω_ae
    have hlim := tendsto_integral_parabolicDiff_mul_testPhi hp1 hδ0 hε hψ hcψ (hH_sm ω) hω_fin
      (hH_supp ω) ht_real (fun k => hη_pos (ns k)) hη_sub_lim
    have hrhs_eq : (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), ∫ y : E, H ω (s, y) * Ψ ((t : ℝ) - s) y) =
        ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : E, F r ω y * Ψ ((t : ℝ) - (r : ℝ)) y) ∂nnvolume := by
      have hconv_s : (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), ∫ y : E, H ω (s, y) * Ψ ((t : ℝ) - s) y) =
          ∫ r in Set.Ioc (0 : ℝ≥0) t,
            (∫ y : E, F' (r, ω, y) * Ψ ((t : ℝ) - (r : ℝ)) y) ∂nnvolume := by
        have hK_sm : StronglyMeasurable (fun q : ℝ × E =>
            (Set.Ioo 0 (t : ℝ)).indicator (fun s => Ψ ((t : ℝ) - s) q.2) q.1) := by
          by_cases hδlt : δ < 1
          · simp only [Ψ, ite_eq_left hδlt]
            have hR_am := (integrable_besselDualityKernel (E := E) (s := 1 + δ) (by linarith)
              (by linarith)).aestronglyMeasurable
            have hinner : StronglyMeasurable (fun q : ℝ × E =>
                (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => 2 * ψ z - Δ ψ z) q.2) := by
              have hm1 : StronglyMeasurable (fun q : (ℝ × E) × E =>
                  heatKernel ((t : ℝ) - q.1.1 + ε) q.2 *
                    (2 * ψ (q.1.2 - q.2) - Δ ψ (q.1.2 - q.2))) :=
                ((measurable_heatKernel_uncurry d).comp
                  (((measurable_const.sub (measurable_fst.comp measurable_fst)).add
                    measurable_const).prodMk measurable_snd)).stronglyMeasurable.mul
                  (((continuous_const.mul hψ.continuous).sub
                    hψ.continuous_laplacian).comp
                    ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable
              have hrew : (fun q : ℝ × E =>
                  (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => 2 * ψ z - Δ ψ z) q.2) =
                  fun q : ℝ × E => ∫ z : E,
                    heatKernel ((t : ℝ) - q.1 + ε) z * (2 * ψ (q.2 - z) - Δ ψ (q.2 - z)) := by
                ext q
                simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rfl
              rw [hrew]; exact hm1.integral_prod_right'
            have hm2 : StronglyMeasurable (fun q : (ℝ × E) × E =>
                hR_am.mk (besselDualityKernel (1 + δ)) q.2 *
                  (heatKernel ((t : ℝ) - q.1.1 + ε) ⋆ fun z => 2 * ψ z - Δ ψ z) (q.1.2 - q.2)) :=
              (hR_am.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
                (hinner.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
                  ((measurable_snd.comp measurable_fst).sub measurable_snd)))
            have hrew2 : (fun q : ℝ × E => (besselDualityKernel (1 + δ) ⋆
                (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => 2 * ψ z - Δ ψ z)) q.2) =
                fun q : ℝ × E => ∫ z : E, hR_am.mk (besselDualityKernel (1 + δ)) z *
                  (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => 2 * ψ z - Δ ψ z) (q.2 - z) := by
              ext q; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
              exact integral_congr_ae (hR_am.ae_eq_mk.mono fun z hz => by dsimp only; rw [hz])
            have hbase : StronglyMeasurable (fun q : ℝ × E => (besselDualityKernel (1 + δ) ⋆
                (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => 2 * ψ z - Δ ψ z)) q.2) := by
              rw [hrew2]; exact hm2.integral_prod_right'
            exact hbase.indicator (measurableSet_Ioo.preimage measurable_fst)
          · simp only [Ψ, ite_eq_right hδlt]
            have hm1 : StronglyMeasurable (fun q : (ℝ × E) × E =>
                heatKernel ((t : ℝ) - q.1.1 + ε) q.2 * (ψ (q.1.2 - q.2) - Δ ψ (q.1.2 - q.2))) :=
              ((measurable_heatKernel_uncurry d).comp
                (((measurable_const.sub (measurable_fst.comp measurable_fst)).add
                  measurable_const).prodMk measurable_snd)).stronglyMeasurable.mul
                ((hψ.continuous.sub hψ.continuous_laplacian).comp
                  ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable
            have hrew : (fun q : ℝ × E =>
                (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => ψ z - Δ ψ z) q.2) =
                fun q : ℝ × E => ∫ z : E,
                  heatKernel ((t : ℝ) - q.1 + ε) z * (ψ (q.2 - z) - Δ ψ (q.2 - z)) := by
              ext q; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rfl
            have hbase : StronglyMeasurable (fun q : ℝ × E =>
                (heatKernel ((t : ℝ) - q.1 + ε) ⋆ fun z => ψ z - Δ ψ z) q.2) := by
              rw [hrew]; exact hm1.integral_prod_right'
            exact hbase.indicator (measurableSet_Ioo.preimage measurable_fst)
        let f_s : ℝ → ℝ := fun s =>
          ∫ y : E, H ω (s, y) * (Set.Ioo 0 (t : ℝ)).indicator (fun s => Ψ ((t : ℝ) - s) y) s
        have hf_s_sm : StronglyMeasurable f_s := ((hH_sm ω).mul hK_sm).integral_prod_right'
        have hpush := integral_Ioc_nnvolume_eq_volume (a := (0 : ℝ≥0)) (b := t)
          hf_s_sm.aestronglyMeasurable
        rw [NNReal.coe_zero] at hpush
        have hlhs_ae : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), ∫ y : E, H ω (s, y) * Ψ ((t : ℝ) - s) y =
            ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f_s s := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne_r : ∀ᵐ s : ℝ ∂volume, s ≠ (t : ℝ) := ae_iff.mpr (by simp)
          filter_upwards [hne_r] with s hne hs
          have hmem : s ∈ Set.Ioo (0 : ℝ) (t : ℝ) := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
          exact integral_congr_ae (.of_forall fun y => by simp only [Set.indicator_of_mem hmem])
        have hrhs_ae : ∫ r in Set.Ioc (0 : ℝ≥0) t, f_s (r : ℝ) ∂nnvolume =
            ∫ r in Set.Ioc (0 : ℝ≥0) t,
              (∫ y : E, F' (r, ω, y) * Ψ ((t : ℝ) - (r : ℝ)) y) ∂nnvolume := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne_nn : ∀ᵐ r ∂nnvolume, r ≠ t := ae_iff.mpr (by
            have hpush_t : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume {(t : ℝ)} = 0 := by
              rw [map_coe_nnvolume]
              exact le_antisymm ((Measure.restrict_le_self _).trans_eq volume_singleton) bot_le
            rw [Measure.map_apply NNReal.continuous_coe.measurable (measurableSet_singleton _)]
              at hpush_t
            have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(t : ℝ)} = {t} := by ext r; simp
            rw [hpre] at hpush_t
            have hset : {r : ℝ≥0 | ¬ r ≠ t} = {t} := by ext r; simp
            rw [hset]
            exact hpush_t)
          filter_upwards [hne_nn] with r hne hr
          have hrT : (r : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) :=
            ⟨NNReal.coe_pos.mpr hr.1, NNReal.coe_le_coe.mpr (hr.2.trans ht.2)⟩
          have hr_oo : (r : ℝ) ∈ Set.Ioo (0 : ℝ) (t : ℝ) :=
            ⟨NNReal.coe_pos.mpr hr.1, NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hr.2 hne)⟩
          exact integral_congr_ae (.of_forall fun y => by
            simp only [H, Set.indicator_of_mem hrT, Set.indicator_of_mem hr_oo, Real.toNNReal_coe])
        rw [hlhs_ae, ← hpush, hrhs_ae]
      rw [hconv_s]
      have hsub_t : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right ht.2
      have hω_ae_t : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
          ∀ᵐ y : E ∂volume, F r ω y = F' (r, ω, y) :=
        MeasureTheory.ae_mono (Measure.restrict_mono hsub_t le_rfl) hω_ae
      refine integral_congr_ae (hω_ae_t.mono fun r hr => ?_)
      exact integral_congr_ae (hr.mono fun y hy => by dsimp only; rw [← hy])
    change Tendsto (fun k : ℕ => ∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), ∫ y : E, H ω (s, y) * Ψ ((t : ℝ) - s) y)) at hlim
    rwa [hrhs_eq] at hlim
  -- Conclude by Fatou's lemma: `∫⁻ ω, ‖RHS(ω) - ∫ g t ω * Φ‖ₑ ^ 2 ∂P = 0`.
  let RHS : Ω → ℝ := fun ω =>
    ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : E, F r ω y * Ψ ((t : ℝ) - (r : ℝ)) y) ∂nnvolume
  have hm_seq (k : ℕ) : Measurable (fun ω : Ω =>
      ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ)) := by
    have hrew1 : (fun ω : Ω => ∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) =
        fun ω : Ω => ∫ x : E,
          D (ns k) (ω, ((t : ℝ), x)) * hΦ_int.aestronglyMeasurable.mk Φ x := funext fun ω =>
      integral_congr_ae (hΦ_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx => by
        dsimp only [Φ]; rw [hx])
    have hm1 : StronglyMeasurable (fun ω : Ω => ∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) := by
      rw [hrew1]
      exact (((hD_sm (ns k)).comp_measurable
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
        (hΦ_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          measurable_snd)).integral_prod_right'
    have hrew2 : (fun ω : Ω => ∫ x : E, g t ω x * Φ x) =
        fun ω : Ω => ∫ x : E, g t ω x * hΦ_int.aestronglyMeasurable.mk Φ x := funext fun ω =>
      integral_congr_ae (hΦ_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx => by
        dsimp only [Φ]; rw [hx])
    have hm2 : StronglyMeasurable (fun ω : Ω => ∫ x : E, g t ω x * Φ x) := by
      rw [hrew2]
      exact ((hg_sm.comp_measurable (measurable_const.prodMk measurable_id)).mul
        (hΦ_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          measurable_snd)).integral_prod_right'
    exact (hm1.sub hm2).eNorm.pow_const (2 : ℝ)
  have hzero : ∫⁻ ω, ‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ) ∂P = 0 := by
    have hfatou_pt : ∀ᵐ ω ∂P,
        ‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ) ≤
        liminf (fun k =>
          ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ))
          atTop := hpt_lim.mono fun ω hω => by
      have ht2 : Tendsto (fun k =>
          ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ))
          atTop (𝓝 (‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ))) :=
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
          (continuous_eNorm.continuousAt.tendsto.comp (hω.sub tendsto_const_nhds)))
      exact ht2.liminf_eq.ge
    refine le_antisymm ?_ bot_le
    calc ∫⁻ ω, ‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, liminf (fun k =>
            ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ))
            atTop ∂P := lintegral_mono_ae hfatou_pt
      _ ≤ liminf (fun k => ∫⁻ ω,
            ‖(∫ x : E, D (ns k) (ω, ((t : ℝ), x)) * Φ x) - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ)
            ∂P) atTop := lintegral_liminf_le hm_seq
      _ = 0 := hpair_l2.liminf_eq
  have hae0 : ∀ᵐ ω ∂P, ‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ) = 0 := by
    have hm_rhs : AEMeasurable (fun ω : Ω =>
        ‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ ^ (2 : ℝ)) P :=
      aemeasurable_of_tendsto_metrizable_ae atTop (fun k => (hm_seq k).aemeasurable)
        (hpt_lim.mono fun ω hω =>
          (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
            (continuous_eNorm.continuousAt.tendsto.comp (hω.sub tendsto_const_nhds)))
    exact (lintegral_eq_zero_iff' hm_rhs).1 hzero
  filter_upwards [hae0] with ω hω
  have h1 : ‖RHS ω - (∫ x : E, g t ω x * Φ x)‖ₑ = 0 :=
    (ENNReal.rpow_eq_zero_iff.mp hω).elim (fun h => h.1) (fun h => absurd h.2 (by norm_num))
  exact (sub_eq_zero.mp (eNorm_eq_zero.mp h1)).symm

end DeterministicMildHelpers

end ProbabilityTheory
