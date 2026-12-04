module

public import PaperLib.Analysis.MetricMeasure.RieszPotential
public import PaperLib.Geometry.SubRiemannian.SharpHLS.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Geometry.SubRiemannian.SharpHLS.ConformalAutomorphism
import PaperLib.Geometry.SubRiemannian.SharpHLS.Existence
import PaperLib.Geometry.SubRiemannian.SharpHLS.SecondVariation
import PaperLib.Geometry.SubRiemannian.SharpHLS.SphericalRieszPairing
import PaperLib.Geometry.SubRiemannian.SharpHLS.WeakCompactness

/-!
# The Frank–Lieb Sharp Hardy–Littlewood–Sobolev Theorem on CR Heisenberg Groups

This module proves the sharp Hardy–Littlewood–Sobolev (HLS) inequality and complete optimizer
classification on the $(2n + 1)$-dimensional CR Heisenberg group `CRHeisenberg n` of homogeneous
dimension $Q_n = 2n + 2$ ($0 < d < Q_n$, critical exponent
$p_{n, d} = \frac{2 Q_n}{2 Q_n - d} \in (1, 2)$), established for $n \ge 1$ by Frank and Lieb
(2012) and for $n = 0$ ($\mathbb{H}^0 \cong \mathbb{R}$) by Lieb (1983), solely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and derives its ergonomic upper-bound,
equality-rigidity, product-measure, complex/real symmetric quadratic, real bilinear, and signed
metric Riesz potential (`MeasureTheory.metricRieszBochner`) corollaries.

## Main declarations

- `CRHeisenberg.frankLieb_sharp_hls`: the sharp HLS inequality with exact constant
  `CRHeisenberg.frankLiebConst n d` and characterization of equality by
  `CRHeisenberg.IsFrankLiebOptimizerPair n d f g`.
- `CRHeisenberg.frankLieb_sharp_hls_le`, `CRHeisenberg.frankLieb_sharp_hls_eq_iff`,
  `CRHeisenberg.frankLieb_sharp_hls_prod`: upper-bound projection, equality-classification
  projection, and product-integral $(\mu_{\mathbb{H}^n} \otimes \mu_{\mathbb{H}^n})$ formulation.
- `CRHeisenberg.frankLieb_sharp_hls_self`, `CRHeisenberg.frankLieb_sharp_hls_real`,
  `CRHeisenberg.frankLieb_sharp_hls_self_real`,
  `CRHeisenberg.frankLieb_sharp_hls_metricRieszBochner_self`: complex symmetric quadratic form,
  real-valued bilinear form, real-valued symmetric quadratic form, and
  `MeasureTheory.metricRieszBochner` quadratic form with complete bubble rigidity.
-/

public section

open Filter MeasureTheory PaperLib.SharpHLS

namespace CRHeisenberg

/-! ### 1. Proof of the Frank–Lieb Sharp HLS Theorem and Optimizer Rigidity -/

section SharpHLSProof

private noncomputable abbrev CSp (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1

private noncomputable abbrev CVol (m : ℕ) : Measure (CSp m) :=
  (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere

private lemma sphericalCayleyScale_pos (n : ℕ) (d : ℝ) : 0 < sphericalCayleyScale n d := by
  rw [sphericalCayleyScale_def]; exact Real.rpow_pos_of_pos two_pos _

private lemma cvol_univ_pos (n : ℕ) : 0 < (CVol (n + 1)) Set.univ := by
  rw [Measure.toSphere_apply_univ]
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℂ (Fin (n + 1))) zero_lt_one).ne'

private lemma eLpNorm_const_one_pos {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ)) :
    0 < (eLpNorm (fun _ : CSp (n + 1) ↦ (1 : ℝ)) (ENNReal.ofReal (hlsExp n d))
      (CVol (n + 1))).toReal := by
  have hp0 : 0 < hlsExp n d := hlsExp_pos hdQ
  have hne : (CVol (n + 1)) ≠ 0 := fun h ↦ (cvol_univ_pos n).ne' (by simp [h])
  rw [eLpNorm_const (1 : ℝ) (ENNReal.ofReal_pos.mpr hp0).ne' hne, Real.eNorm_of_nonneg zero_le_one,
    ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.toReal_pos (ENNReal.rpow_pos (cvol_univ_pos n) (measure_ne_top _ _)).ne'
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)).ne

private lemma centered_complex_of_re_im {n : ℕ} {d : ℝ} (hdQ : d < (homogDim n : ℝ))
    {G : CSp (n + 1) → ℝ} (hG_nn : ∀ ζ, 0 ≤ G ζ)
    (hG_mem : MemLp G (ENNReal.ofReal (hlsExp n d)) (CVol (n + 1)))
    (hre_im : ∀ r : Fin (n + 1),
      (∫ ζ, (ζ.1 r).re * G ζ ^ hlsExp n d ∂CVol (n + 1) = 0) ∧
      (∫ ζ, (ζ.1 r).im * G ζ ^ hlsExp n d ∂CVol (n + 1) = 0)) :
    ∀ r : Fin (n + 1),
      ∫ ζ, ζ.1 r * ((G ζ ^ hlsExp n d : ℝ) : ℂ) ∂CVol (n + 1) = 0 := by
  intro r
  have hp0 : 0 < hlsExp n d := hlsExp_pos hdQ
  have hGp_int : Integrable (fun ζ ↦ G ζ ^ hlsExp n d) (CVol (n + 1)) := by
    have hnorm := hG_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hnorm
    exact hnorm.congr (.of_forall fun ζ ↦ by dsimp only; rw [Real.norm_of_nonneg (hG_nn ζ)])
  have hcoord : Integrable (fun ζ : CSp (n + 1) ↦ ζ.1 r * ((G ζ ^ hlsExp n d : ℝ) : ℂ))
      (CVol (n + 1)) :=
    hGp_int.norm.mono'
      (((by fun_prop : Continuous fun ζ : CSp (n + 1) ↦ ζ.1 r).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hGp_int.aestronglyMeasurable))
      (.of_forall fun ζ ↦ by
        dsimp only []; rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((PiLp.norm_apply_le ζ.1 r).trans_eq (norm_eq_of_mem_sphere ζ)))
  apply Complex.ext
  · change Complex.reCLM (∫ ζ, ζ.1 r * ((G ζ ^ hlsExp n d : ℝ) : ℂ) ∂CVol (n + 1)) = 0
    rw [← Complex.reCLM.integral_comp_comm hcoord]
    simpa [Complex.reCLM_apply, Complex.mul_re] using (hre_im r).1
  · change Complex.imCLM (∫ ζ, ζ.1 r * ((G ζ ^ hlsExp n d : ℝ) : ℂ) ∂CVol (n + 1)) = 0
    rw [← Complex.imCLM.integral_comp_comm hcoord]
    simpa [Complex.imCLM_apply, Complex.mul_im] using (hre_im r).2

private lemma sphericalRieszPairing_const_one_eq {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) :
    sphericalRieszPairing n d (fun _ ↦ 1) (fun _ ↦ 1) =
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm (fun _ : CSp (n + 1) ↦ (1 : ℝ)) (ENNReal.ofReal (hlsExp n d))
          (CVol (n + 1))).toReal ^ 2 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let σ := CVol (n + 1)
  let p := hlsExp n d
  let f₀ : CRHeisenberg n → ℝ := sphereToCayley n d (fun _ ↦ 1)
  let f₀C : CRHeisenberg n → ℂ := fun η ↦ (f₀ η : ℂ)
  have hf₀_mem : MemLp f₀ (ENNReal.ofReal p) μ :=
    (memLp_sphereToCayley_iff hdQ).mpr (memLp_const 1)
  have hf₀C_norm : eLpNorm f₀C (ENNReal.ofReal p) μ = eLpNorm f₀ (ENNReal.ofReal p) μ :=
    eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf₀_mem.aestronglyMeasurable)
      hf₀_mem.aestronglyMeasurable (.of_forall fun _ ↦ by simp [f₀C])
  have hf₀C_mem : MemLp f₀C (ENNReal.ofReal p) μ :=
    memLp_iff.mpr (hf₀C_norm.symm ▸ hf₀_mem.eLpNorm_lt_top)
  obtain ⟨c', δ, b, hδ, hbub⟩ :=
    exists_bubble_of_sphereAutomorphJacobian (n := n) d (a := 0) (by simp) 1
  have hbub' : ∀ η : CRHeisenberg n,
      f₀ η = c' * frankLiebProfile n d (dilation δ (b⁻¹ * η)) := fun η ↦ by
    have h := hbub η
    have hJ0 : sphereAutomorphJacobian (0 : EuclideanSpace ℂ (Fin (n + 1))) (cayleyTransform η) =
        1 := by
      rw [sphereAutomorphJacobian_def]; simp
    simpa [f₀, sphereToCayley_def, hJ0] using h
  have hopt : IsFrankLiebOptimizerPair n d f₀C f₀C := by
    rw [isFrankLiebOptimizerPair_iff]
    refine Or.inr (Or.inr ⟨(c' : ℂ), (c' : ℂ), δ, b, hδ, ?_, ?_⟩)
    · exact .of_forall fun η ↦ by simp [f₀C, hbub' η]
    · exact .of_forall fun ξ ↦ by simp [f₀C, hbub' ξ]
  have hnorm_eq := norm_integral_eq_frankLiebConst_of_isFrankLiebOptimizerPair hd0 hdQ
    hf₀C_mem hf₀C_mem hopt
  have hf₀_nn : ∀ η, 0 ≤ f₀ η := fun η ↦ by
    rw [show f₀ η = cayleyJacobian η ^ (1 / p) * 1 by dsimp only [f₀]; rw [sphereToCayley_def]]
    exact mul_nonneg (Real.rpow_nonneg (cayleyJacobian_pos η).le _) zero_le_one
  have hint_nn : 0 ≤ ∫ η, (∫ ξ, f₀ η * f₀ ξ / koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ :=
    integral_nonneg fun η ↦ integral_nonneg fun ξ ↦
      div_nonneg (mul_nonneg (hf₀_nn η) (hf₀_nn ξ)) (Real.rpow_nonneg (koranyiNorm_nonneg _) _)
  have hint_eq :
      ‖∫ η, (∫ ξ, starRingEnd ℂ (f₀C η) * f₀C ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ‖ =
        ∫ η, (∫ ξ, f₀ η * f₀ ξ / koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ := by
    have hpt : ∀ η ξ : CRHeisenberg n,
        starRingEnd ℂ (f₀C η) * f₀C ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) =
          ((f₀ η * f₀ ξ / koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) := fun η ξ ↦ by simp [f₀C]
    simp_rw [hpt, integral_complex_ofReal]
    rw [Complex.norm_real, Real.norm_of_nonneg hint_nn]
  rw [hint_eq, hf₀C_norm, eLpNorm_sphereToCayley hdQ] at hnorm_eq
  rw [sphericalRieszPairing_eq_heisenberg hd0 hdQ]
  change sphericalCayleyScale n d *
      (∫ η, (∫ ξ, f₀ η * f₀ ξ / koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ) = _
  rw [hnorm_eq]; ring

private lemma sphericalRieszPairing_le_sharp {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) {H : CSp (n + 1) → ℝ}
    (hH : MemLp H (ENNReal.ofReal (hlsExp n d)) (CVol (n + 1))) :
    sphericalRieszPairing n d H H ≤
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm H (ENNReal.ofReal (hlsExp n d)) (CVol (n + 1))).toReal ^ 2 := by
  let σ := CVol (n + 1)
  let p := hlsExp n d
  have hp0 : 0 < p := hlsExp_pos hdQ
  obtain ⟨G₀, hG₀_nn, hG₀_mem, hG₀_norm, _, hG₀_max⟩ := exists_sphericalRiesz_maximizer hd0 hdQ
  have hG₀_int_pos : 0 < ∫ ζ, G₀ ζ ^ p ∂σ := by
    have h := integral_abs_rpow_eq_eLpNorm_rpow hp0 hG₀_mem
    have habs : (fun ζ ↦ |G₀ ζ| ^ p) = fun ζ ↦ G₀ ζ ^ p :=
      funext fun ζ ↦ by rw [abs_of_nonneg (hG₀_nn ζ)]
    rw [habs, hG₀_norm, Real.one_rpow] at h
    linarith
  obtain ⟨a, ha, hG₁_re_im⟩ := exists_ballAutomorph_centered hdQ hG₀_nn hG₀_mem hG₀_int_pos
  let G₁ : CSp (n + 1) → ℝ := conformalPush n d a ha G₀
  have hG₁_nn : ∀ ζ, 0 ≤ G₁ ζ := fun ζ ↦ by
    dsimp only [G₁]; rw [conformalPush_def]
    exact mul_nonneg (Real.rpow_nonneg (sphereAutomorphJacobian_pos ha ζ).le _) (hG₀_nn _)
  have hG₁_mem : MemLp G₁ (ENNReal.ofReal p) σ := (memLp_conformalPush hdQ ha G₀).mp hG₀_mem
  have hG₁_norm : (eLpNorm G₁ (ENNReal.ofReal p) σ).toReal = 1 := by
    rw [eLpNorm_conformalPush hdQ ha G₀]; exact hG₀_norm
  have hG₁_nz : ¬ G₁ =ᵐ[σ] 0 := fun h0 ↦ by
    have hnorm0 : eLpNorm G₁ (ENNReal.ofReal p) σ = 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mpr h0
    rw [hnorm0, ENNReal.toReal_zero] at hG₁_norm
    norm_num at hG₁_norm
  have hG₁_pair : sphericalRieszPairing n d G₁ G₁ = sphericalRieszPairing n d G₀ G₀ := by
    rw [sphericalRieszPairing_def, sphericalRieszPairing_def]
    exact integral_sphericalRieszKernel_conformalPush hd0 ha G₀ G₀
  have hG₁_max : ∀ F : CSp (n + 1) → ℝ, MemLp F (ENNReal.ofReal p) σ →
      sphericalRieszPairing n d F F * (eLpNorm G₁ (ENNReal.ofReal p) σ).toReal ^ 2 ≤
        sphericalRieszPairing n d G₁ G₁ * (eLpNorm F (ENNReal.ofReal p) σ).toReal ^ 2 := by
    intro F hF
    rw [hG₁_norm, one_pow, mul_one, hG₁_pair]
    exact hG₀_max F hF
  obtain ⟨c, hc_pos, hG₁_const⟩ := secondVariation_centered_maximizer_const hd0 hdQ hG₁_mem
    (.of_forall hG₁_nn) hG₁_nz (centered_complex_of_re_im hdQ hG₁_nn hG₁_mem hG₁_re_im) hG₁_max
  have hG₁_norm_eq : (eLpNorm G₁ (ENNReal.ofReal p) σ).toReal =
      c * (eLpNorm (fun _ : CSp (n + 1) ↦ (1 : ℝ)) (ENNReal.ofReal p) σ).toReal := by
    have hcongr : eLpNorm G₁ (ENNReal.ofReal p) σ =
        eLpNorm (c • (fun _ : CSp (n + 1) ↦ (1 : ℝ))) (ENNReal.ofReal p) σ :=
      eLpNorm_congr_ae (hG₁_const.mono fun ζ hζ ↦ by simpa using hζ)
    rw [hcongr, eLpNorm_const_smul, Real.eNorm_of_nonneg hc_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le]
  have hG₁_pair_eq : sphericalRieszPairing n d G₁ G₁ =
      c ^ 2 * sphericalRieszPairing n d (fun _ ↦ 1) (fun _ ↦ 1) := by
    have hcongr : sphericalRieszPairing n d G₁ G₁ =
        sphericalRieszPairing n d (fun _ ↦ c) (fun _ ↦ c) := by
      rw [sphericalRieszPairing_def, sphericalRieszPairing_def]
      have hprod : (fun x : CSp (n + 1) × CSp (n + 1) ↦
          MvPolynomial.sphericalRieszKernel n (((homogDim n : ℝ) - d) / 2) x.1 x.2 *
            G₁ x.1 * G₁ x.2) =ᵐ[σ.prod σ]
          fun x ↦ MvPolynomial.sphericalRieszKernel n (((homogDim n : ℝ) - d) / 2) x.1 x.2 *
            c * c := by
        filter_upwards
          [hG₁_const.comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).tendsto_ae,
           hG₁_const.comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).tendsto_ae]
          with x hx1 hx2
        simp only [Function.comp_apply] at hx1 hx2
        rw [hx1, hx2]
      rw [← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ hG₁_mem hG₁_mem),
        ← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ (memLp_const c)
          (memLp_const c))]
      exact integral_congr_ae hprod
    rw [hcongr, sphericalRieszPairing_def, sphericalRieszPairing_def]
    have hinner : ∀ ζ : CSp (n + 1),
        ∫ ζ', MvPolynomial.sphericalRieszKernel n (((homogDim n : ℝ) - d) / 2) ζ ζ' * c * c ∂σ =
          c ^ 2 * ∫ ζ', MvPolynomial.sphericalRieszKernel n
            (((homogDim n : ℝ) - d) / 2) ζ ζ' * 1 * 1 ∂σ := fun ζ ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ζ' ↦ by ring)
    change ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n (((homogDim n : ℝ) - d) / 2)
        ζ ζ' * c * c ∂σ) ∂σ = _
    simp_rw [hinner, integral_const_mul]
    rfl
  have hmax_H := hG₁_max H hH
  rw [hG₁_norm_eq, hG₁_pair_eq, sphericalRieszPairing_const_one_eq hd0 hdQ] at hmax_H
  have hpos_fac : 0 < (c * (eLpNorm (fun _ : CSp (n + 1) ↦ (1 : ℝ))
      (ENNReal.ofReal p) σ).toReal) ^ 2 :=
    sq_pos_of_pos (mul_pos hc_pos (eLpNorm_const_one_pos hdQ))
  have hrew : sphericalRieszPairing n d H H *
        (c * (eLpNorm (fun _ : CSp (n + 1) ↦ (1 : ℝ)) (ENNReal.ofReal p) σ).toReal) ^ 2 ≤
      (sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm H (ENNReal.ofReal p) σ).toReal ^ 2) *
        (c * (eLpNorm (fun _ : CSp (n + 1) ↦ (1 : ℝ)) (ENNReal.ofReal p) σ).toReal) ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hrew hpos_fac

private lemma bubble_of_nonneg_spherical_eq {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ)) {h : CRHeisenberg n → ℝ}
    (hh_nn : ∀ η, 0 ≤ h η) (hh_mem : MemLp h (ENNReal.ofReal (hlsExp n d))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hh_nz : ¬ h =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0)
    (heq : sphericalRieszPairing n d (cayleyToSphere n d h) (cayleyToSphere n d h) =
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm (cayleyToSphere n d h) (ENNReal.ofReal (hlsExp n d)) (CVol (n + 1))).toReal ^ 2) :
    ∃ (c' δ : ℝ) (b : CRHeisenberg n), 0 < c' ∧ 0 < δ ∧
      h =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
        fun η ↦ c' * frankLiebProfile n d (dilation δ (b⁻¹ * η)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let σ := CVol (n + 1)
  let p := hlsExp n d
  have hp0 : 0 < p := hlsExp_pos hdQ
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let F : CSp (n + 1) → ℝ := cayleyToSphere n d h
  have hF_nn : ∀ ζ, 0 ≤ F ζ := fun ζ ↦ by
    dsimp only [F]; rw [cayleyToSphere_def]
    split_ifs with hζ
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (cayleyJacobian_pos _).le _) (hh_nn _)
  have hF_mem : MemLp F (ENNReal.ofReal p) σ := (memLp_cayleyToSphere_iff hdQ).mpr hh_mem
  have hF_norm_pos : 0 < (eLpNorm F (ENNReal.ofReal p) σ).toReal := by
    refine ENNReal.toReal_pos ?_ hF_mem.eLpNorm_lt_top.ne
    intro h0
    rw [eLpNorm_cayleyToSphere hdQ] at h0
    exact hh_nz ((eLpNorm_eq_zero_iff hp_ne0).mp h0)
  have hF_int_pos : 0 < ∫ ζ, F ζ ^ p ∂σ := by
    have hint := integral_abs_rpow_eq_eLpNorm_rpow hp0 hF_mem
    have habs : (fun ζ ↦ |F ζ| ^ p) = fun ζ ↦ F ζ ^ p :=
      funext fun ζ ↦ by rw [abs_of_nonneg (hF_nn ζ)]
    rw [habs] at hint
    rw [hint]
    exact Real.rpow_pos_of_pos hF_norm_pos p
  obtain ⟨a, ha, hG_re_im⟩ := exists_ballAutomorph_centered hdQ hF_nn hF_mem hF_int_pos
  let G : CSp (n + 1) → ℝ := conformalPush n d a ha F
  have hG_nn : ∀ ζ, 0 ≤ G ζ := fun ζ ↦ by
    dsimp only [G]; rw [conformalPush_def]
    exact mul_nonneg (Real.rpow_nonneg (sphereAutomorphJacobian_pos ha ζ).le _) (hF_nn _)
  have hG_mem : MemLp G (ENNReal.ofReal p) σ := (memLp_conformalPush hdQ ha F).mp hF_mem
  have hG_norm : eLpNorm G (ENNReal.ofReal p) σ = eLpNorm F (ENNReal.ofReal p) σ :=
    eLpNorm_conformalPush hdQ ha F
  have hG_nz : ¬ G =ᵐ[σ] 0 := fun h0 ↦ by
    have he0 : eLpNorm G (ENNReal.ofReal p) σ = 0 := (eLpNorm_eq_zero_iff hp_ne0).mpr h0
    rw [hG_norm] at he0
    rw [he0, ENNReal.toReal_zero] at hF_norm_pos
    exact lt_irrefl 0 hF_norm_pos
  have hG_pair : sphericalRieszPairing n d G G = sphericalRieszPairing n d F F := by
    rw [sphericalRieszPairing_def, sphericalRieszPairing_def]
    exact integral_sphericalRieszKernel_conformalPush hd0 ha F F
  have hG_max : ∀ H : CSp (n + 1) → ℝ, MemLp H (ENNReal.ofReal p) σ →
      sphericalRieszPairing n d H H * (eLpNorm G (ENNReal.ofReal p) σ).toReal ^ 2 ≤
        sphericalRieszPairing n d G G * (eLpNorm H (ENNReal.ofReal p) σ).toReal ^ 2 := by
    intro H hH
    rw [hG_pair, hG_norm, heq]
    have hle := sphericalRieszPairing_le_sharp hd0 hdQ hH
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (eLpNorm F (ENNReal.ofReal p) σ).toReal)
    linarith
  obtain ⟨c, hc_pos, hG_const⟩ := secondVariation_centered_maximizer_const hd0 hdQ hG_mem
    (.of_forall hG_nn) hG_nz (centered_complex_of_re_im hdQ hG_nn hG_mem hG_re_im) hG_max
  -- Invert `conformalPush n d a ha` via `eLpNorm_conformalPush`
  let F_bub : CSp (n + 1) → ℝ := conformalPush n d a ha (fun _ ↦ c)
  have hinv_pt : ∀ ζ : CSp (n + 1), conformalPush n d a ha G ζ = F ζ := fun ζ ↦ by
    dsimp only [G]
    rw [conformalPush_def, conformalPush_def, sphereAutomorph_invol a ha ζ, ← mul_assoc,
      ← Real.mul_rpow (sphereAutomorphJacobian_pos ha ζ).le
        (sphereAutomorphJacobian_pos ha _).le,
      mul_comm (sphereAutomorphJacobian a ζ) _, sphereAutomorphJacobian_comp_self ha ζ,
      Real.one_rpow, one_mul]
  have hsub_push : conformalPush n d a ha (fun ζ ↦ G ζ - c) = fun ζ ↦ F ζ - F_bub ζ :=
    funext fun ζ ↦ by
      rw [conformalPush_def, show F ζ - F_bub ζ = conformalPush n d a ha G ζ -
        conformalPush n d a ha (fun _ ↦ c) ζ by rw [hinv_pt],
        conformalPush_def, conformalPush_def]
      ring
  have hF_ae : F =ᵐ[σ] F_bub := by
    have hdiff0 : (fun ζ ↦ G ζ - c) =ᵐ[σ] 0 :=
      hG_const.mono fun ζ hζ ↦ sub_eq_zero.mpr hζ
    have he0 : eLpNorm (fun ζ ↦ F ζ - F_bub ζ) (ENNReal.ofReal p) σ = 0 := by
      rw [← hsub_push, eLpNorm_conformalPush hdQ ha]
      exact (eLpNorm_eq_zero_iff hp_ne0).mpr hdiff0
    exact ((eLpNorm_eq_zero_iff hp_ne0).mp he0).mono fun ζ hζ ↦ sub_eq_zero.mp hζ
  -- Pull back to `CRHeisenberg n` via `sphereToCayley` and `eLpNorm_sphereToCayley`
  have hh_ae_pull : h =ᵐ[μ] sphereToCayley n d F_bub := by
    have hsub_pull : sphereToCayley n d (fun ζ ↦ F ζ - F_bub ζ) =
        fun η ↦ h η - sphereToCayley n d F_bub η :=
      funext fun η ↦ by
        rw [sphereToCayley_def, show h η = sphereToCayley n d F η from
          (sphereToCayley_cayleyToSphere n d h η).symm, sphereToCayley_def, sphereToCayley_def]
        ring
    have he0 : eLpNorm (fun η ↦ h η - sphereToCayley n d F_bub η) (ENNReal.ofReal p) μ = 0 := by
      rw [← hsub_pull, eLpNorm_sphereToCayley hdQ]
      exact (eLpNorm_eq_zero_iff hp_ne0).mpr (hF_ae.mono fun ζ hζ ↦ sub_eq_zero.mpr hζ)
    exact ((eLpNorm_eq_zero_iff hp_ne0).mp he0).mono fun η hη ↦ sub_eq_zero.mp hη
  obtain ⟨c', δ, b, hδ, hbub⟩ := exists_bubble_of_sphereAutomorphJacobian (n := n) d ha c
  have hpull_eq : ∀ η : CRHeisenberg n,
      sphereToCayley n d F_bub η = c' * frankLiebProfile n d (dilation δ (b⁻¹ * η)) := fun η ↦ by
    rw [sphereToCayley_def]
    dsimp only [F_bub]
    rw [conformalPush_def, mul_comm (sphereAutomorphJacobian a (cayleyTransform η) ^ (1 / p)) c]
    exact hbub η
  have hh_bub : h =ᵐ[μ] fun η ↦ c' * frankLiebProfile n d (dilation δ (b⁻¹ * η)) :=
    hh_ae_pull.trans (.of_forall hpull_eq)
  have hc'_pos : 0 < c' := by
    have hpt := hbub 1
    have hlhs : 0 < cayleyJacobian (1 : CRHeisenberg n) ^ (1 / p) *
        (c * sphereAutomorphJacobian a (cayleyTransform (1 : CRHeisenberg n)) ^ (1 / p)) :=
      mul_pos (Real.rpow_pos_of_pos (cayleyJacobian_pos 1) _)
        (mul_pos hc_pos (Real.rpow_pos_of_pos (sphereAutomorphJacobian_pos ha _) _))
    rw [hpt] at hlhs
    exact pos_of_mul_pos_left hlhs (frankLiebProfile_pos n d _).le
  exact ⟨c', δ, b, hc'_pos, hδ, hh_bub⟩

private lemma haarMeasure_singleton_zero (n : ℕ) (η : CRHeisenberg n) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) {η} = 0 :=
  (MeasureTheory.isAhlforsRegularWith_constants (homogDim n)
    (HomogeneousGroup.haarMeasure (CRHeisenberg n))).2.measure_singleton_eq_zero
      (by rw [homogDim_def]; positivity) η

private lemma complex_eq_norm_of_re_eq_norm {w : ℂ} (h : w.re = ‖w‖) : w = (‖w‖ : ℂ) := by
  have him : w.im = 0 := by
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [h] at hsq
    nlinarith [sq_nonneg w.im]
  exact Complex.ext (by simp [h]) (by simp [him])

/-- **Frank–Lieb Sharp Hardy–Littlewood–Sobolev Inequality and Optimizer Rigidity**:
for $n \in \mathbb{N}$, $0 < d < Q_n = 2n + 2$, critical exponent
$p_{n, d} = \frac{2 Q_n}{2 Q_n - d}$, and all $f, g \in L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$,
$$\left|\int_{\mathbb{H}^n} \left(\int_{\mathbb{H}^n}
    \frac{\overline{f(\eta)}\,g(\xi)}{\|\eta^{-1}\xi\|_{\mathrm{K}}^d}
    \,d\mu_{\mathbb{H}^n}(\xi)\right) d\mu_{\mathbb{H}^n}(\eta)\right|
  \le C_{\mathrm{FL}}(n, d)\,\|f\|_{L^{p_{n, d}}(\mathbb{H}^n)}
    \,\|g\|_{L^{p_{n, d}}(\mathbb{H}^n)},$$
with equality if and only if $(f, g)$ is a Frank–Lieb optimizer pair
(`IsFrankLiebOptimizerPair n d f g`).

References:
- Rupert L. Frank and Elliott H. Lieb, *Sharp constants in several inequalities on the Heisenberg
  group*, Ann. of Math. (2) **176** (2012), no. 1, 349–381, Theorem 2.1 (for $n \ge 1$).
- Elliott H. Lieb, *Sharp constants in the Hardy–Littlewood–Sobolev and related inequalities*,
  Ann. of Math. (2) **118** (1983), no. 2, 349–374, Theorem 2.6 (for $n = 0$, where
  $\mathbb{H}^0 \cong \mathbb{R}$). -/
theorem frankLieb_sharp_hls {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ∧
    (‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ↔
      IsFrankLiebOptimizerPair n d f g) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let σ := CVol (n + 1)
  let p := hlsExp n d
  have hp0 : 0 < p := hlsExp_pos hdQ
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hsc_pos : 0 < sphericalCayleyScale n d := sphericalCayleyScale_pos n d
  have hC_pos : 0 < frankLiebConst n d := frankLiebConst_pos hdQ
  let f_abs : CRHeisenberg n → ℝ := fun η ↦ ‖f η‖
  let g_abs : CRHeisenberg n → ℝ := fun ξ ↦ ‖g ξ‖
  have hf_abs_mem : MemLp f_abs (ENNReal.ofReal p) μ := hf.norm
  have hg_abs_mem : MemLp g_abs (ENNReal.ofReal p) μ := hg.norm
  have hf_abs_norm : eLpNorm f_abs (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal p) μ :=
    eLpNorm_congr_norm_ae hf_abs_mem.aestronglyMeasurable hf.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [f_abs])
  have hg_abs_norm : eLpNorm g_abs (ENNReal.ofReal p) μ = eLpNorm g (ENNReal.ofReal p) μ :=
    eLpNorm_congr_norm_ae hg_abs_mem.aestronglyMeasurable hg.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [g_abs])
  let F : CSp (n + 1) → ℝ := cayleyToSphere n d f_abs
  let G : CSp (n + 1) → ℝ := cayleyToSphere n d g_abs
  have hF_mem : MemLp F (ENNReal.ofReal p) σ := (memLp_cayleyToSphere_iff hdQ).mpr hf_abs_mem
  have hG_mem : MemLp G (ENNReal.ofReal p) σ := (memLp_cayleyToSphere_iff hdQ).mpr hg_abs_mem
  have hF_norm : eLpNorm F (ENNReal.ofReal p) σ = eLpNorm f (ENNReal.ofReal p) μ := by
    rw [eLpNorm_cayleyToSphere hdQ, hf_abs_norm]
  have hG_norm : eLpNorm G (ENNReal.ofReal p) σ = eLpNorm g (ENNReal.ofReal p) μ := by
    rw [eLpNorm_cayleyToSphere hdQ, hg_abs_norm]
  let H : CRHeisenberg n × CRHeisenberg n → ℂ := fun x ↦
    starRingEnd ℂ (f x.1) * g x.2 / ((koranyiNorm (x.1⁻¹ * x.2) ^ d : ℝ) : ℂ)
  have hH_int : Integrable H (μ.prod μ) := integrable_frankLiebKernel_prod hd0 hdQ hf hg
  have hI_eq_prod :
      ∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ =
        ∫ x, H x ∂(μ.prod μ) :=
    (integral_prod_frankLiebKernel_eq hd0 hdQ hf hg).symm
  have hH_norm_eq : ∀ x : CRHeisenberg n × CRHeisenberg n,
      ‖H x‖ = f_abs x.1 * g_abs x.2 / koranyiNorm (x.1⁻¹ * x.2) ^ d := fun x ↦ by
    dsimp only [H, f_abs, g_abs]
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (koranyiNorm_nonneg _) _)]
  have hint_norm_eq :
      ∫ x, ‖H x‖ ∂(μ.prod μ) = (sphericalCayleyScale n d)⁻¹ * sphericalRieszPairing n d F G := by
    rw [integral_congr_ae (.of_forall hH_norm_eq),
      integral_prod _ (hH_int.norm.congr (.of_forall hH_norm_eq)),
      sphericalRieszPairing_eq_heisenberg hd0 hdQ]
    simp_rw [F, G, sphereToCayley_cayleyToSphere]
    rw [inv_mul_cancel_left₀ hsc_pos.ne']
  -- Chain of inequalities: triangle → Cauchy–Schwarz → diagonal sharp HLS
  have htri : ‖∫ x, H x ∂(μ.prod μ)‖ ≤ ∫ x, ‖H x‖ ∂(μ.prod μ) :=
    norm_integral_le_integral_norm H
  have hFG_nn : 0 ≤ sphericalRieszPairing n d F G := by
    have h1 : 0 ≤ ∫ x, ‖H x‖ ∂(μ.prod μ) := integral_nonneg fun _ ↦ norm_nonneg _
    rw [hint_norm_eq] at h1
    exact nonneg_of_mul_nonneg_right h1 (inv_pos.mpr hsc_pos)
  have hCS : sphericalRieszPairing n d F G ≤
      Real.sqrt (sphericalRieszPairing n d F F) * Real.sqrt (sphericalRieszPairing n d G G) := by
    simpa only [abs_of_nonneg hFG_nn] using
      sphericalRieszPairing_cauchySchwarz hd0 hdQ hF_mem hG_mem
  have hFF_le : sphericalRieszPairing n d F F ≤
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ 2 := by
    have h := sphericalRieszPairing_le_sharp hd0 hdQ hF_mem
    rwa [hF_norm] at h
  have hGG_le : sphericalRieszPairing n d G G ≤
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ 2 := by
    have h := sphericalRieszPairing_le_sharp hd0 hdQ hG_mem
    rwa [hG_norm] at h
  have hsqrt_F : Real.sqrt (sphericalRieszPairing n d F F) ≤
      Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
        (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
    calc Real.sqrt (sphericalRieszPairing n d F F)
        ≤ Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d *
            (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ 2) := Real.sqrt_le_sqrt hFF_le
      _ = Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
            (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
          rw [Real.sqrt_mul (mul_pos hsc_pos hC_pos).le, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hsqrt_G : Real.sqrt (sphericalRieszPairing n d G G) ≤
      Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
        (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
    calc Real.sqrt (sphericalRieszPairing n d G G)
        ≤ Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d *
            (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ 2) := Real.sqrt_le_sqrt hGG_le
      _ = Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
            (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
          rw [Real.sqrt_mul (mul_pos hsc_pos hC_pos).le, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hFG_le : sphericalRieszPairing n d F G ≤
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
    calc sphericalRieszPairing n d F G
        ≤ Real.sqrt (sphericalRieszPairing n d F F) *
            Real.sqrt (sphericalRieszPairing n d G G) := hCS
      _ ≤ (Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
            (eLpNorm f (ENNReal.ofReal p) μ).toReal) *
          (Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
            (eLpNorm g (ENNReal.ofReal p) μ).toReal) :=
          mul_le_mul hsqrt_F hsqrt_G (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
      _ = (Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d) *
            Real.sqrt (sphericalCayleyScale n d * frankLiebConst n d)) *
          (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
          ring
      _ = sphericalCayleyScale n d * frankLiebConst n d *
          (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
          rw [Real.mul_self_sqrt (mul_pos hsc_pos hC_pos).le]
  have hle : ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ /
        ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ‖ ≤
      frankLiebConst n d * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
        (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
    rw [hI_eq_prod]
    calc ‖∫ x, H x ∂(μ.prod μ)‖
        ≤ ∫ x, ‖H x‖ ∂(μ.prod μ) := htri
      _ = (sphericalCayleyScale n d)⁻¹ * sphericalRieszPairing n d F G := hint_norm_eq
      _ ≤ (sphericalCayleyScale n d)⁻¹ *
            (sphericalCayleyScale n d * frankLiebConst n d *
              (eLpNorm f (ENNReal.ofReal p) μ).toReal *
              (eLpNorm g (ENNReal.ofReal p) μ).toReal) :=
          mul_le_mul_of_nonneg_left hFG_le (inv_pos.mpr hsc_pos).le
      _ = frankLiebConst n d * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
            (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
          field_simp [hsc_pos.ne']
  refine ⟨hle, ⟨?_, norm_integral_eq_frankLiebConst_of_isFrankLiebOptimizerPair hd0 hdQ hf hg⟩⟩
  -- Necessity of `IsFrankLiebOptimizerPair n d f g`
  intro heq_main
  rw [isFrankLiebOptimizerPair_iff]
  by_cases hf0 : f =ᵐ[μ] 0
  · exact Or.inl hf0
  by_cases hg0 : g =ᵐ[μ] 0
  · exact Or.inr (Or.inl hg0)
  have hf_norm_pos : 0 < (eLpNorm f (ENNReal.ofReal p) μ).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hf0 ((eLpNorm_eq_zero_iff hp_ne0).mp h0)) hf.eLpNorm_lt_top.ne
  have hg_norm_pos : 0 < (eLpNorm g (ENNReal.ofReal p) μ).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hg0 ((eLpNorm_eq_zero_iff hp_ne0).mp h0)) hg.eLpNorm_lt_top.ne
  have hRHS_pos : 0 < frankLiebConst n d * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
      (eLpNorm g (ENNReal.ofReal p) μ).toReal :=
    mul_pos (mul_pos hC_pos hf_norm_pos) hg_norm_pos
  -- Force equality in every step of the chain
  have htri_eq : ‖∫ x, H x ∂(μ.prod μ)‖ = ∫ x, ‖H x‖ ∂(μ.prod μ) := by
    have hupper : ∫ x, ‖H x‖ ∂(μ.prod μ) ≤
        frankLiebConst n d * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
      rw [hint_norm_eq]
      calc (sphericalCayleyScale n d)⁻¹ * sphericalRieszPairing n d F G
          ≤ (sphericalCayleyScale n d)⁻¹ *
              (sphericalCayleyScale n d * frankLiebConst n d *
                (eLpNorm f (ENNReal.ofReal p) μ).toReal *
                (eLpNorm g (ENNReal.ofReal p) μ).toReal) :=
            mul_le_mul_of_nonneg_left hFG_le (inv_pos.mpr hsc_pos).le
        _ = _ := by field_simp [hsc_pos.ne']
    rw [hI_eq_prod] at heq_main
    linarith
  have hFG_eq : sphericalRieszPairing n d F G =
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
    rw [hI_eq_prod] at heq_main
    have h1 : (sphericalCayleyScale n d)⁻¹ * sphericalRieszPairing n d F G =
        frankLiebConst n d * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal := by linarith
    calc sphericalRieszPairing n d F G
        = sphericalCayleyScale n d *
            ((sphericalCayleyScale n d)⁻¹ * sphericalRieszPairing n d F G) := by
          rw [mul_inv_cancel_left₀ hsc_pos.ne']
      _ = sphericalCayleyScale n d *
            (frankLiebConst n d * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
              (eLpNorm g (ENNReal.ofReal p) μ).toReal) := by rw [h1]
      _ = _ := by ring
  have hCS_eq : sphericalRieszPairing n d F G ^ 2 =
      sphericalRieszPairing n d F F * sphericalRieszPairing n d G G := by
    have hprod_le : sphericalRieszPairing n d F F * sphericalRieszPairing n d G G ≤
        (sphericalCayleyScale n d * frankLiebConst n d *
          (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal) ^ 2 := by
      have h1 := mul_le_mul hFF_le hGG_le (sphericalRieszPairing_nonneg hd0 hdQ hG_mem)
        (by positivity)
      linarith
    have hsq_le : sphericalRieszPairing n d F G ^ 2 ≤
        sphericalRieszPairing n d F F * sphericalRieszPairing n d G G := by
      have hsq := pow_le_pow_left₀ hFG_nn hCS 2
      rwa [mul_pow, Real.sq_sqrt (sphericalRieszPairing_nonneg hd0 hdQ hF_mem),
        Real.sq_sqrt (sphericalRieszPairing_nonneg hd0 hdQ hG_mem)] at hsq
    rw [← hFG_eq] at hprod_le
    exact le_antisymm hsq_le hprod_le
  have hFF_eq : sphericalRieszPairing n d F F =
      sphericalCayleyScale n d * frankLiebConst n d *
        (eLpNorm F (ENNReal.ofReal p) σ).toReal ^ 2 := by
    rw [hF_norm]
    refine le_antisymm hFF_le ?_
    by_contra hlt
    push Not at hlt
    have hGG_pos : 0 < sphericalRieszPairing n d G G := by
      have hsq : 0 < sphericalRieszPairing n d F G ^ 2 := by
        rw [hFG_eq]; positivity
      rw [hCS_eq] at hsq
      exact pos_of_mul_pos_right hsq (sphericalRieszPairing_nonneg hd0 hdQ hF_mem)
    have hstrict : sphericalRieszPairing n d F F * sphericalRieszPairing n d G G <
        (sphericalCayleyScale n d * frankLiebConst n d *
          (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ 2) *
        (sphericalCayleyScale n d * frankLiebConst n d *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ 2) := by
      calc sphericalRieszPairing n d F F * sphericalRieszPairing n d G G
          < (sphericalCayleyScale n d * frankLiebConst n d *
              (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ 2) *
            sphericalRieszPairing n d G G := mul_lt_mul_of_pos_right hlt hGG_pos
        _ ≤ _ := mul_le_mul_of_nonneg_left hGG_le (by positivity)
    rw [← hCS_eq, hFG_eq] at hstrict
    nlinarith
  -- Step A: `|f|` is a positive Frank–Lieb bubble
  have hf_abs_nz : ¬ f_abs =ᵐ[μ] 0 := fun h0 ↦ hf0 (h0.mono fun η hη ↦ norm_eq_zero.mp hη)
  obtain ⟨c_f, δ, b, hcf_pos, hδ, hf_abs_bub⟩ :=
    bubble_of_nonneg_spherical_eq hd0 hdQ (fun _ ↦ norm_nonneg _) hf_abs_mem hf_abs_nz hFF_eq
  -- Step B: Cauchy–Schwarz equality gives `|g| =ᵐ λ * |f|` with `λ > 0`
  have hF_nz : ¬ F =ᵐ[σ] 0 := fun h0 ↦ by
    have he0 : eLpNorm F (ENNReal.ofReal p) σ = 0 := (eLpNorm_eq_zero_iff hp_ne0).mpr h0
    rw [hF_norm] at he0
    exact hf0 ((eLpNorm_eq_zero_iff hp_ne0).mp he0)
  have hG_nz : ¬ G =ᵐ[σ] 0 := fun h0 ↦ by
    have he0 : eLpNorm G (ENNReal.ofReal p) σ = 0 := (eLpNorm_eq_zero_iff hp_ne0).mpr h0
    rw [hG_norm] at he0
    exact hg0 ((eLpNorm_eq_zero_iff hp_ne0).mp he0)
  have hCS_iff := (sphericalRieszPairing_cauchySchwarz_eq_iff hd0 hdQ hG_mem hF_mem).mp (by
    rw [sphericalRieszPairing_symm hd0 hdQ hG_mem hF_mem, mul_comm]; exact hCS_eq)
  obtain ⟨lam, hG_lam⟩ : ∃ lam : ℝ, G =ᵐ[σ] fun ζ ↦ lam * F ζ := by
    rcases hCS_iff with h1 | h2 | h3
    · exact (hG_nz h1).elim
    · exact (hF_nz h2).elim
    · exact h3
  have hg_abs_lam : g_abs =ᵐ[μ] fun ξ ↦ lam * f_abs ξ := by
    have hsub : sphereToCayley n d (fun ζ ↦ G ζ - lam * F ζ) =
        fun ξ ↦ g_abs ξ - lam * f_abs ξ := funext fun ξ ↦ by
      rw [sphereToCayley_def, show g_abs ξ = sphereToCayley n d G ξ from
        (sphereToCayley_cayleyToSphere n d g_abs ξ).symm,
        show f_abs ξ = sphereToCayley n d F ξ from
        (sphereToCayley_cayleyToSphere n d f_abs ξ).symm, sphereToCayley_def, sphereToCayley_def]
      ring
    have he0 : eLpNorm (fun ξ ↦ g_abs ξ - lam * f_abs ξ) (ENNReal.ofReal p) μ = 0 := by
      rw [← hsub, eLpNorm_sphereToCayley hdQ]
      exact (eLpNorm_eq_zero_iff hp_ne0).mpr (hG_lam.mono fun ζ hζ ↦ sub_eq_zero.mpr hζ)
    exact ((eLpNorm_eq_zero_iff hp_ne0).mp he0).mono fun ξ hξ ↦ sub_eq_zero.mp hξ
  have hg_abs_bub : g_abs =ᵐ[μ]
      fun ξ ↦ (lam * c_f) * frankLiebProfile n d (dilation δ (b⁻¹ * ξ)) := by
    filter_upwards [hg_abs_lam, hf_abs_bub] with ξ h1 h2
    rw [h1]; dsimp only [f_abs]; rw [h2]; ring
  have hlam_pos : 0 < lam := by
    by_contra hle0
    push Not at hle0
    have hg_zero : g =ᵐ[μ] 0 := by
      filter_upwards [hg_abs_bub] with ξ hξ
      have hge0 : 0 ≤ ‖g ξ‖ := norm_nonneg _
      have hle_z : (lam * c_f) * frankLiebProfile n d (dilation δ (b⁻¹ * ξ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle0 hcf_pos.le)
          (frankLiebProfile_pos n d _).le
      exact norm_eq_zero.mp (le_antisymm (hξ.le.trans hle_z) hge0)
    exact hg0 hg_zero
  -- Step C: Equality in the complex triangle inequality forces constant phases for `f` and `g`
  set Z : ℂ := ∫ x, H x ∂(μ.prod μ)
  have hZ_norm_pos : 0 < ‖Z‖ := by rw [hI_eq_prod] at heq_main; linarith
  set u : ℂ := Z / (‖Z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
      div_self hZ_norm_pos.ne']
  have hu_mul : u * starRingEnd ℂ u = 1 := by
    rw [mul_comm, Complex.conj_mul', hu_norm]; simp
  have hre_Z : (starRingEnd ℂ u * Z).re = ‖Z‖ := by
    have hZ_eq : Z = (‖Z‖ : ℂ) * u := by
      dsimp only [u]; field_simp [Complex.ofReal_ne_zero.mpr hZ_norm_pos.ne']
    conv_lhs => rw [hZ_eq]
    rw [show starRingEnd ℂ u * ((‖Z‖ : ℂ) * u) = (‖Z‖ : ℂ) * (u * starRingEnd ℂ u) by ring,
      hu_mul, mul_one, Complex.ofReal_re]
  let ψ : CRHeisenberg n × CRHeisenberg n → ℝ := fun x ↦ ‖H x‖ - (starRingEnd ℂ u * H x).re
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ by
    dsimp only [ψ]
    have hle1 : (starRingEnd ℂ u * H x).re ≤ ‖starRingEnd ℂ u * H x‖ := Complex.re_le_norm _
    rw [norm_mul, Complex.norm_conj, hu_norm, one_mul] at hle1
    linarith
  have hψ_int : Integrable ψ (μ.prod μ) :=
    hH_int.norm.sub (Complex.reCLM.integrable_comp (hH_int.const_mul (starRingEnd ℂ u)))
  have hψ_zero : ∫ x, ψ x ∂(μ.prod μ) = 0 := by
    have hsub_int : ∫ x, ψ x ∂(μ.prod μ) =
        (∫ x, ‖H x‖ ∂(μ.prod μ)) - ∫ x, Complex.reCLM (starRingEnd ℂ u * H x) ∂(μ.prod μ) :=
      integral_sub hH_int.norm
        (Complex.reCLM.integrable_comp (hH_int.const_mul (starRingEnd ℂ u)))
    rw [hsub_int, Complex.reCLM.integral_comp_comm (hH_int.const_mul (starRingEnd ℂ u)),
      integral_const_mul]
    change (∫ x, ‖H x‖ ∂(μ.prod μ)) - (starRingEnd ℂ u * Z).re = 0
    rw [hre_Z, htri_eq, sub_self]
  have hH_phase_prod : ∀ᵐ x ∂(μ.prod μ), H x = u * (‖H x‖ : ℂ) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hψ_nn hψ_int).mp hψ_zero] with x hx
    have hre : (starRingEnd ℂ u * H x).re = ‖starRingEnd ℂ u * H x‖ := by
      have h1 : ‖H x‖ = (starRingEnd ℂ u * H x).re := sub_eq_zero.mp hx
      rw [norm_mul, Complex.norm_conj, hu_norm, one_mul, h1]
    have hceq := complex_eq_norm_of_re_eq_norm hre
    rw [norm_mul, Complex.norm_conj, hu_norm, one_mul] at hceq
    calc H x = (u * starRingEnd ℂ u) * H x := by rw [hu_mul, one_mul]
      _ = u * (starRingEnd ℂ u * H x) := by ring
      _ = u * (‖H x‖ : ℂ) := by rw [hceq]
  have hf_ne0_ae : ∀ᵐ η ∂μ, f η ≠ 0 := by
    filter_upwards [hf_abs_bub] with η hη
    have hpos : 0 < ‖f η‖ := by
      rw [hη]; exact mul_pos hcf_pos (frankLiebProfile_pos n d _)
    exact norm_pos_iff.mp hpos
  have hg_ne0_ae : ∀ᵐ ξ ∂μ, g ξ ≠ 0 := by
    filter_upwards [hg_abs_bub] with ξ hξ
    have hpos : 0 < ‖g ξ‖ := by
      change 0 < g_abs ξ; rw [hξ]
      exact mul_pos (mul_pos hlam_pos hcf_pos) (frankLiebProfile_pos n d _)
    exact norm_pos_iff.mp hpos
  have hμ_pos : μ Set.univ ≠ 0 := by
    intro h0
    have : f =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (Set.subset_univ _) h0
    exact hf0 this
  have hμ_ne : μ ≠ 0 := fun h ↦ hμ_pos (by simp [h])
  have hneBot : (ae μ).NeBot := ae_neBot.mpr hμ_ne
  have hgood_η : ∀ᵐ η ∂μ, f η ≠ 0 ∧ ∀ᵐ ξ ∂μ, H (η, ξ) = u * (‖H (η, ξ)‖ : ℂ) :=
    hf_ne0_ae.and (Measure.ae_ae_of_ae_prod hH_phase_prod)
  obtain ⟨η₀, hfη₀, hξ_phase⟩ := @Filter.Eventually.exists _ _ _ hneBot hgood_η
  have hne_η₀ : ∀ᵐ ξ ∂μ, ξ ≠ η₀ := by
    rw [ae_iff]; simpa using haarMeasure_singleton_zero n η₀
  set ω_g : ℂ := u * (‖f η₀‖ : ℂ) / starRingEnd ℂ (f η₀)
  have hg_phase : ∀ᵐ ξ ∂μ, g ξ = ω_g * (g_abs ξ : ℂ) := by
    filter_upwards [hξ_phase, hne_η₀] with ξ hHξ hne
    have hKpos : 0 < koranyiNorm (η₀⁻¹ * ξ) ^ d := by
      refine Real.rpow_pos_of_pos (lt_of_le_of_ne (koranyiNorm_nonneg _) ?_) d
      intro h0
      exact hne (inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp h0.symm)).symm
    have hK0 : ((koranyiNorm (η₀⁻¹ * ξ) ^ d : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hKpos.ne'
    have hmul := congrArg (· * ((koranyiNorm (η₀⁻¹ * ξ) ^ d : ℝ) : ℂ)) hHξ
    dsimp only [H] at hmul
    rw [div_mul_cancel₀ _ hK0, hH_norm_eq (η₀, ξ)] at hmul
    have hrhs : u * ((f_abs η₀ * g_abs ξ / koranyiNorm (η₀⁻¹ * ξ) ^ d : ℝ) : ℂ) *
        ((koranyiNorm (η₀⁻¹ * ξ) ^ d : ℝ) : ℂ) = u * (‖f η₀‖ : ℂ) * (g_abs ξ : ℂ) := by
      dsimp only [f_abs]; push_cast; field_simp [hK0]
    rw [hrhs] at hmul
    have hconj_ne : starRingEnd ℂ (f η₀) ≠ 0 := by simpa using hfη₀
    dsimp only [ω_g]
    exact mul_left_cancel₀ hconj_ne (by rw [hmul]; field_simp [hconj_ne])
  have hH_phase_swap : ∀ᵐ x ∂(μ.prod μ), H (x.2, x.1) = u * (‖H (x.2, x.1)‖ : ℂ) := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
      ⟨measurable_swap.aemeasurable, by rw [Measure.prod_swap]⟩
    exact hqmp.ae hH_phase_prod
  have hgood_ξ : ∀ᵐ ξ ∂μ, g ξ ≠ 0 ∧ ∀ᵐ η ∂μ, H (η, ξ) = u * (‖H (η, ξ)‖ : ℂ) :=
    hg_ne0_ae.and (Measure.ae_ae_of_ae_prod hH_phase_swap)
  obtain ⟨ξ₀, hgξ₀, hη_phase⟩ := @Filter.Eventually.exists _ _ _ hneBot hgood_ξ
  have hne_ξ₀ : ∀ᵐ η ∂μ, η ≠ ξ₀ := by
    rw [ae_iff]; simpa using haarMeasure_singleton_zero n ξ₀
  set ω_f : ℂ := starRingEnd ℂ (u * (‖g ξ₀‖ : ℂ) / g ξ₀)
  have hf_phase : ∀ᵐ η ∂μ, f η = ω_f * (f_abs η : ℂ) := by
    filter_upwards [hη_phase, hne_ξ₀] with η hHη hne
    have hKpos : 0 < koranyiNorm (η⁻¹ * ξ₀) ^ d := by
      refine Real.rpow_pos_of_pos (lt_of_le_of_ne (koranyiNorm_nonneg _) ?_) d
      intro h0
      exact hne (inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp h0.symm))
    have hK0 : ((koranyiNorm (η⁻¹ * ξ₀) ^ d : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hKpos.ne'
    have hmul := congrArg (· * ((koranyiNorm (η⁻¹ * ξ₀) ^ d : ℝ) : ℂ)) hHη
    dsimp only [H] at hmul
    rw [div_mul_cancel₀ _ hK0, hH_norm_eq (η, ξ₀)] at hmul
    have hrhs : u * ((f_abs η * g_abs ξ₀ / koranyiNorm (η⁻¹ * ξ₀) ^ d : ℝ) : ℂ) *
        ((koranyiNorm (η⁻¹ * ξ₀) ^ d : ℝ) : ℂ) = (u * (‖g ξ₀‖ : ℂ)) * (f_abs η : ℂ) := by
      dsimp only [g_abs]; push_cast; field_simp [hK0]
    rw [hrhs] at hmul
    have hconj_eq : starRingEnd ℂ (f η) = (u * (‖g ξ₀‖ : ℂ) / g ξ₀) * (f_abs η : ℂ) :=
      mul_right_cancel₀ hgξ₀ (by rw [hmul]; field_simp [hgξ₀])
    have hstar := congrArg (starRingEnd ℂ) hconj_eq
    simpa [ω_f] using hstar
  refine Or.inr (Or.inr ⟨ω_f * (c_f : ℂ), ω_g * ((lam * c_f : ℝ) : ℂ), δ, b, hδ, ?_, ?_⟩)
  · filter_upwards [hf_phase, hf_abs_bub] with η h1 h2
    rw [h1]; dsimp only [f_abs]; rw [h2]; push_cast; ring
  · filter_upwards [hg_phase, hg_abs_bub] with ξ h1 h2
    rw [h1, h2]; push_cast; ring

end SharpHLSProof

/-! ### 2. Upper-Bound, Equality, Product-Measure, Real, and Symmetric Corollaries -/

section Corollaries

/-- Sharp upper bound of the Frank–Lieb Hardy–Littlewood–Sobolev inequality on `CRHeisenberg n`
for $0 < d < Q_n$ and $f, g \in L^{p_{n, d}}(\mathbb{H}^n; \mathbb{C})$. -/
theorem frankLieb_sharp_hls_le {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal :=
  (frankLieb_sharp_hls hd0 hdQ hf hg).1

/-- Complete characterization of equality in the Frank–Lieb sharp Hardy–Littlewood–Sobolev
inequality on `CRHeisenberg n` ($0 < d < Q_n$) by `IsFrankLiebOptimizerPair n d f g`. -/
theorem frankLieb_sharp_hls_eq_iff {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * g ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ↔
      IsFrankLiebOptimizerPair n d f g :=
  (frankLieb_sharp_hls hd0 hdQ hf hg).2

/-- Product-measure $(\mu_{\mathbb{H}^n} \otimes \mu_{\mathbb{H}^n})$ formulation of the Frank–Lieb
sharp Hardy–Littlewood–Sobolev inequality and optimizer classification on `CRHeisenberg n`. -/
theorem frankLieb_sharp_hls_prod {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖∫ p : CRHeisenberg n × CRHeisenberg n,
          starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)
        ∂((HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod
          (HomogeneousGroup.haarMeasure (CRHeisenberg n)))‖ ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ∧
    (‖∫ p : CRHeisenberg n × CRHeisenberg n,
          starRingEnd ℂ (f p.1) * g p.2 / ((koranyiNorm (p.1⁻¹ * p.2) ^ d : ℝ) : ℂ)
        ∂((HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod
          (HomogeneousGroup.haarMeasure (CRHeisenberg n)))‖ =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ↔
      IsFrankLiebOptimizerPair n d f g) := by
  rw [integral_prod_frankLiebKernel_eq hd0 hdQ hf hg]
  exact frankLieb_sharp_hls hd0 hdQ hf hg

/-- Complex symmetric quadratic specialization ($g = f$) of the Frank–Lieb sharp
Hardy–Littlewood–Sobolev inequality on `CRHeisenberg n`, with single-bubble equality
characterization (absorbing the almost-everywhere zero case into $c = 0$). -/
theorem frankLieb_sharp_hls_self {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f : CRHeisenberg n → ℂ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * f ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 ∧
    (‖∫ η, (∫ ξ, starRingEnd ℂ (f η) * f ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 ↔
      ∃ (c : ℂ) (δ : ℝ) (a : CRHeisenberg n),
        0 < δ ∧
        f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
          (fun η ↦ c * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hsq : frankLiebConst n d * (eLpNorm f (ENNReal.ofReal (hlsExp n d)) μ).toReal ^ 2 =
      frankLiebConst n d * (eLpNorm f (ENNReal.ofReal (hlsExp n d)) μ).toReal *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d)) μ).toReal := by ring
  rw [hsq]
  refine ⟨frankLieb_sharp_hls_le hd0 hdQ hf hf,
    (frankLieb_sharp_hls_eq_iff hd0 hdQ hf hf).trans ?_⟩
  rw [isFrankLiebOptimizerPair_iff]
  constructor
  · rintro (hf0 | hf0 | ⟨c, _, δ, a, hδ, hfb, _⟩)
    · exact ⟨0, 1, 1, zero_lt_one, hf0.trans (.of_forall fun _ ↦ by simp)⟩
    · exact ⟨0, 1, 1, zero_lt_one, hf0.trans (.of_forall fun _ ↦ by simp)⟩
    · exact ⟨c, δ, a, hδ, hfb⟩
  · rintro ⟨c, δ, a, hδ, hfb⟩
    exact Or.inr (Or.inr ⟨c, c, δ, a, hδ, hfb, hfb⟩)

/-- Real-valued bilinear specialization of the Frank–Lieb sharp Hardy–Littlewood–Sobolev
inequality on `CRHeisenberg n` ($0 < d < Q_n$), with real-amplitude bubble optimizer rigidity. -/
theorem frankLieb_sharp_hls_real {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f g : CRHeisenberg n → ℝ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : MemLp g (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    |∫ η, (∫ ξ, f η * g ξ / koranyiNorm (η⁻¹ * ξ) ^ d
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ∧
    (|∫ η, (∫ ξ, f η * g ξ / koranyiNorm (η⁻¹ * ξ) ^ d
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal *
        (eLpNorm g (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ↔
      (f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
        (g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] 0) ∨
        ∃ (c c' δ : ℝ) (a : CRHeisenberg n),
          0 < δ ∧
          f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
            (fun η ↦ c * frankLiebProfile n d (dilation δ (a⁻¹ * η))) ∧
          g =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
            (fun ξ ↦ c' * frankLiebProfile n d (dilation δ (a⁻¹ * ξ)))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let p := ENNReal.ofReal (hlsExp n d)
  let fC : CRHeisenberg n → ℂ := fun η ↦ (f η : ℂ)
  let gC : CRHeisenberg n → ℂ := fun ξ ↦ (g ξ : ℂ)
  have hfC_meas : AEStronglyMeasurable fC μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hgC_meas : AEStronglyMeasurable gC μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hfC_norm : eLpNorm fC p μ = eLpNorm f p μ :=
    eLpNorm_congr_norm_ae hfC_meas hf.aestronglyMeasurable (.of_forall fun _ ↦ by simp [fC])
  have hgC_norm : eLpNorm gC p μ = eLpNorm g p μ :=
    eLpNorm_congr_norm_ae hgC_meas hg.aestronglyMeasurable (.of_forall fun _ ↦ by simp [gC])
  have hfC : MemLp fC p μ := memLp_iff.mpr (hfC_norm.symm ▸ hf.eLpNorm_lt_top)
  have hgC : MemLp gC p μ := memLp_iff.mpr (hgC_norm.symm ▸ hg.eLpNorm_lt_top)
  have hint :
      ‖∫ η, (∫ ξ, starRingEnd ℂ (fC η) * gC ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ‖ =
        |∫ η, (∫ ξ, f η * g ξ / koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ| := by
    have hpt : ∀ η ξ : CRHeisenberg n,
        starRingEnd ℂ (fC η) * gC ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) =
          ((f η * g ξ / koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) := fun η ξ ↦ by simp [fC, gC]
    simp_rw [hpt, integral_complex_ofReal]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hmain := frankLieb_sharp_hls hd0 hdQ hfC hgC
  change ‖∫ η, (∫ ξ, starRingEnd ℂ (fC η) * gC ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ‖ ≤
        frankLiebConst n d * (eLpNorm fC p μ).toReal * (eLpNorm gC p μ).toReal ∧
      (‖∫ η, (∫ ξ, starRingEnd ℂ (fC η) * gC ξ / ((koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ‖ =
        frankLiebConst n d * (eLpNorm fC p μ).toReal * (eLpNorm gC p μ).toReal ↔
        IsFrankLiebOptimizerPair n d fC gC) at hmain
  rw [hint, hfC_norm, hgC_norm] at hmain
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  rw [isFrankLiebOptimizerPair_iff]
  constructor
  · rintro (hf0 | hg0 | ⟨c, c', δ, a, hδ, hfb, hgb⟩)
    · exact Or.inl (hf0.mono fun η hη ↦ Complex.ofReal_eq_zero.mp hη)
    · exact Or.inr (Or.inl (hg0.mono fun ξ hξ ↦ Complex.ofReal_eq_zero.mp hξ))
    · refine Or.inr (Or.inr ⟨c.re, c'.re, δ, a, hδ, ?_, ?_⟩)
      · exact hfb.mono fun η hη ↦ by
          have hre := congrArg Complex.re hη
          simpa [fC] using hre
      · exact hgb.mono fun ξ hξ ↦ by
          have hre := congrArg Complex.re hξ
          simpa [gC] using hre
  · rintro (hf0 | hg0 | ⟨c, c', δ, a, hδ, hfb, hgb⟩)
    · exact Or.inl (hf0.mono fun η hη ↦ by simp [fC, hη])
    · exact Or.inr (Or.inl (hg0.mono fun ξ hξ ↦ by simp [gC, hξ]))
    · refine Or.inr (Or.inr ⟨(c : ℂ), (c' : ℂ), δ, a, hδ, ?_, ?_⟩)
      · exact hfb.mono fun η hη ↦ by
          change (f η : ℂ) = (c : ℂ) * (frankLiebProfile n d (dilation δ (a⁻¹ * η)) : ℂ)
          rw [hη, Complex.ofReal_mul]
      · exact hgb.mono fun ξ hξ ↦ by
          change (g ξ : ℂ) = (c' : ℂ) * (frankLiebProfile n d (dilation δ (a⁻¹ * ξ)) : ℂ)
          rw [hξ, Complex.ofReal_mul]

/-- Real-valued symmetric quadratic specialization ($g = f$) of the Frank–Lieb sharp
Hardy–Littlewood–Sobolev inequality on `CRHeisenberg n` ($0 < d < Q_n$), with single real-bubble
equality characterization. -/
theorem frankLieb_sharp_hls_self_real {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f : CRHeisenberg n → ℝ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    |∫ η, (∫ ξ, f η * f ξ / koranyiNorm (η⁻¹ * ξ) ^ d
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 ∧
    (|∫ η, (∫ ξ, f η * f ξ / koranyiNorm (η⁻¹ * ξ) ^ d
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 ↔
      ∃ (c δ : ℝ) (a : CRHeisenberg n),
        0 < δ ∧
        f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
          (fun η ↦ c * frankLiebProfile n d (dilation δ (a⁻¹ * η)))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hsq : frankLiebConst n d * (eLpNorm f (ENNReal.ofReal (hlsExp n d)) μ).toReal ^ 2 =
      frankLiebConst n d * (eLpNorm f (ENNReal.ofReal (hlsExp n d)) μ).toReal *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d)) μ).toReal := by ring
  rw [hsq]
  have hreal := frankLieb_sharp_hls_real hd0 hdQ hf hf
  refine ⟨hreal.1, hreal.2.trans ?_⟩
  constructor
  · rintro (hf0 | hf0 | ⟨c, _, δ, a, hδ, hfb, _⟩)
    · exact ⟨0, 1, 1, zero_lt_one, hf0.trans (.of_forall fun _ ↦ by simp)⟩
    · exact ⟨0, 1, 1, zero_lt_one, hf0.trans (.of_forall fun _ ↦ by simp)⟩
    · exact ⟨c, δ, a, hδ, hfb⟩
  · rintro ⟨c, δ, a, hδ, hfb⟩
    exact Or.inr (Or.inr ⟨c, c, δ, a, hδ, hfb, hfb⟩)

/-- Signed Bochner metric Riesz potential (`MeasureTheory.metricRieszBochner`) formulation of the
real symmetric Frank–Lieb sharp Hardy–Littlewood–Sobolev inequality on `CRHeisenberg n` at Riesz
order $\alpha = Q_n - d \in (0, Q_n)$. -/
theorem frankLieb_sharp_hls_metricRieszBochner_self {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (homogDim n : ℝ))
    {f : CRHeisenberg n → ℝ}
    (hf : MemLp f (ENNReal.ofReal (hlsExp n d)) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    |∫ η, f η *
          MeasureTheory.metricRieszBochner
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))
            (homogDim n) ((homogDim n : ℝ) - d) f η
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| ≤
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 ∧
    (|∫ η, f η *
          MeasureTheory.metricRieszBochner
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))
            (homogDim n) ((homogDim n : ℝ) - d) f η
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| =
      frankLiebConst n d *
        (eLpNorm f (ENNReal.ofReal (hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ 2 ↔
      ∃ (c δ : ℝ) (a : CRHeisenberg n),
        0 < δ ∧
        f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)]
          (fun η ↦ c * frankLiebProfile n d (dilation δ (a⁻¹ * η)))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hriesz :
      ∫ η, f η * MeasureTheory.metricRieszBochner μ (homogDim n) ((homogDim n : ℝ) - d) f η ∂μ =
        ∫ η, (∫ ξ, f η * f ξ / koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ := by
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [MeasureTheory.metricRieszBochner_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [dist_def, show (homogDim n : ℝ) - d - (homogDim n : ℝ) = -d by ring,
      Real.rpow_neg (koranyiNorm_nonneg _), div_eq_mul_inv]
    ring
  rw [hriesz]
  exact frankLieb_sharp_hls_self_real hd0 hdQ hf

end Corollaries

end CRHeisenberg
