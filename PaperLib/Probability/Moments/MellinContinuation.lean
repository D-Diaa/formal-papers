module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Landau's Analytic Continuation Theorem for Mellin Transforms

Analyticity and iterated differentiation of complex Mellin/moment transforms
$z \mapsto \int X^z\,\mathrm{d}P$ on right half-planes for $(0, 1]$-valued random variables,
Landau's theorem extending integrability and analytic identities up to the first real singularity,
pole blow-up divergence at and below a real divergence abscissa, and the Lebesgue example on
$(0, 1)$.

## Main declarations

- `MeasureTheory.integrable_rpow_of_le`: integrability of `ω ↦ (X ω) ^ t` for all `t ≥ a` whenever
  `0 < X ≤ 1` a.e. and `∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞`.
- `MeasureTheory.analyticOnNhd_integral_rpow`: analyticity of `z ↦ ∫ ω, (X ω : ℂ) ^ z ∂P` on
  `{z : ℂ | a < z.re}` whenever `0 < X ≤ 1` a.e. and `∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞`.
- `MeasureTheory.iteratedDeriv_integral_rpow`: the `n`-th complex derivative equals
  `∫ ω, (Complex.log (X ω : ℂ)) ^ n * (X ω : ℂ) ^ z ∂P` on `{z : ℂ | a < z.re}`.
- `MeasureTheory.integral_rpow_eq_of_analyticOn`: Landau's Mellin continuation theorem extending
  `Integrable (fun ω ↦ (X ω) ^ t) P` and `∫ ω, (X ω) ^ t ∂P = (f t).re` from `(b, c)` to `(a, ∞)`.
- `MeasureTheory.lintegral_rpow_eq_top_of_tendsto_atTop` and
  `MeasureTheory.not_integrable_rpow_of_tendsto_atTop`: pole blow-up divergence for all `t ≤ lam₀`.
- `MeasureTheory.integral_rpow_volume_Ioo_zero_one`,
  `MeasureTheory.lintegral_rpow_volume_Ioo_zero_one_eq_top`, and
  `MeasureTheory.not_integrable_rpow_volume_Ioo_zero_one`: Mellin transform and pole divergence for
  Lebesgue measure on `(0, 1)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Nat

namespace MeasureTheory

section AnalyticHalfPlane

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `0 < X ≤ 1` a.e. and `∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞`, then `ω ↦ (X ω) ^ t` is
integrable for every `t ≥ a`. -/
theorem integrable_rpow_of_le {X : Ω → ℝ} {a t : ℝ}
    (hX : AEMeasurable X P) (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (ha : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞) (hat : a ≤ t) :
    Integrable (fun ω ↦ (X ω) ^ t) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (X ω) ^ t) P :=
    (hX.pow_const t).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (X ω) ^ t :=
    hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le t
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp ?_
  have hle : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P ≤ ∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P :=
    lintegral_mono_ae <| hX_unit.mono fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hω.1 hω.2 hat)
  exact (hle.trans_lt ha).ne

private lemma Ioi_subset_interior_integrableExpSet_log {X : Ω → ℝ} {a : ℝ}
    (hX : AEMeasurable X P) (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (ha : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞) :
    Ioi a ⊆ interior (integrableExpSet (fun ω ↦ Real.log (X ω)) P) := by
  refine interior_maximal (fun t ht ↦ ?_) isOpen_Ioi
  have hint := integrable_rpow_of_le hX hX_unit ha (le_of_lt ht)
  refine hint.congr <| hX_unit.mono fun ω hω ↦ ?_
  dsimp only
  rw [Real.rpow_def_of_pos hω.1, mul_comm]

private lemma integral_cpow_eq_complexMGF_log {X : Ω → ℝ}
    (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1) :
    (fun z : ℂ ↦ ∫ ω, (X ω : ℂ) ^ z ∂P) = complexMGF (fun ω ↦ Real.log (X ω)) P := by
  funext z
  refine integral_congr_ae <| hX_unit.mono fun ω hω ↦ ?_
  dsimp only
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hω.1.ne'),
    Complex.ofReal_log hω.1.le, mul_comm]

/-- If `0 < X ≤ 1` a.e. and `∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞`, then the complex Mellin
transform `z ↦ ∫ ω, (X ω : ℂ) ^ z ∂P` is analytic on `{z : ℂ | a < z.re}`. -/
theorem analyticOnNhd_integral_rpow {X : Ω → ℝ} {a : ℝ}
    (hX : AEMeasurable X P) (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (ha : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ ω, (X ω : ℂ) ^ z ∂P) {z : ℂ | a < z.re} := by
  rw [integral_cpow_eq_complexMGF_log hX_unit]
  exact analyticOnNhd_complexMGF.mono fun z hz ↦
    Ioi_subset_interior_integrableExpSet_log hX hX_unit ha hz

/-- On `{z : ℂ | a < z.re}`, the `n`-th complex derivative of `z ↦ ∫ ω, (X ω : ℂ) ^ z ∂P` equals
`∫ ω, (Complex.log (X ω : ℂ)) ^ n * (X ω : ℂ) ^ z ∂P`. -/
theorem iteratedDeriv_integral_rpow {X : Ω → ℝ} {a : ℝ}
    (hX : AEMeasurable X P) (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (ha : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ a) ∂P < ∞)
    {z : ℂ} (hz : a < z.re) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ ∫ ω, (X ω : ℂ) ^ w ∂P) z =
      ∫ ω, (Complex.log (X ω : ℂ)) ^ n * (X ω : ℂ) ^ z ∂P := by
  rw [integral_cpow_eq_complexMGF_log hX_unit,
    iteratedDeriv_complexMGF (Ioi_subset_interior_integrableExpSet_log hX hX_unit ha hz) n]
  refine integral_congr_ae <| hX_unit.mono fun ω hω ↦ ?_
  dsimp only
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hω.1.ne'),
    Complex.ofReal_log hω.1.le, mul_comm (z : ℂ)]

end AnalyticHalfPlane

section LandauContinuation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Schwarz-symmetrized analytic function `z ↦ (f z + conj (f (conj z))) / 2`, which is real on
`ℝ` and equals `(f t).re` at every real `t`. -/
private def schwarzSymm (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f z + starRingEnd ℂ (f (starRingEnd ℂ z))) / 2

private lemma schwarzSymm_ofReal (f : ℂ → ℂ) (t : ℝ) :
    schwarzSymm f (t : ℂ) = ((f t).re : ℂ) := by
  simp only [schwarzSymm, Complex.conj_ofReal]
  rw [Complex.add_conj]
  push_cast
  ring

private lemma analyticAt_schwarzSymm_ofReal {f : ℂ → ℂ} {t : ℝ} (hf : AnalyticAt ℂ f (t : ℂ)) :
    AnalyticAt ℂ (schwarzSymm f) (t : ℂ) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z)))
      (Metric.ball (t : ℂ) r) := by
    intro z hz
    have hconj_mem : starRingEnd ℂ z ∈ Metric.ball (t : ℂ) r := by
      rw [Metric.mem_ball] at hz ⊢
      have : dist (starRingEnd ℂ z) (t : ℂ) = dist (starRingEnd ℂ z) (starRingEnd ℂ (t : ℂ)) := by
        rw [Complex.conj_ofReal]
      rw [this, Complex.dist_eq, ← map_sub, Complex.norm_conj, ← Complex.dist_eq]
      exact hz
    have hd : DifferentiableAt ℂ f (starRingEnd ℂ z) := (hball hconj_mem).differentiableAt
    exact (differentiableAt_conj_conj_iff.mpr hd).differentiableWithinAt
  have han_conj : AnalyticAt ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (t : ℂ) :=
    (hdiff.analyticOnNhd Metric.isOpen_ball) (t : ℂ) (Metric.mem_ball_self hr)
  have hdiv : AnalyticAt ℂ (fun z ↦ (f z + starRingEnd ℂ (f (starRingEnd ℂ z))) / (2 : ℂ))
      (t : ℂ) := (hf.add han_conj).div analyticAt_const (by norm_num)
  exact hdiv

private lemma aemeasurable_of_integrable_rpow_Ioo {X : Ω → ℝ} {b c : ℝ}
    (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1) (hbc : b < c)
    (hint : ∀ t ∈ Ioo b c, Integrable (fun ω ↦ (X ω) ^ t) P) :
    AEMeasurable X P := by
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ Ioo b c, t₀ ≠ 0 := by
    by_cases h0 : (b + c) / 2 = 0
    · exact ⟨(b + 3 * c) / 4, ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨(b + c) / 2, ⟨by linarith, by linarith⟩, h0⟩
  have hm : AEMeasurable (fun ω ↦ ((X ω) ^ t₀) ^ t₀⁻¹) P :=
    (hint t₀ ht₀_mem).aemeasurable.pow_const t₀⁻¹
  refine hm.congr <| hX_unit.mono fun ω hω ↦ ?_
  exact Real.rpow_rpow_inv hω.1.le ht₀_ne

private lemma eq_iteratedDeriv_on_Ioi {X : Ω → ℝ} {a b c s : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hX : AEMeasurable X P) (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (has : a ≤ s) (hsb : s ≤ b) (hbc : b < c)
    (hU : ∀ t ∈ Ioi a, (t : ℂ) ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hmatch : ∀ t ∈ Ioo b c,
      Integrable (fun ω ↦ (X ω) ^ t) P ∧ ∫ ω, (X ω) ^ t ∂P = (f t).re)
    (hs_int : ∀ t ∈ Ioi s, Integrable (fun ω ↦ (X ω) ^ t) P) :
    (∀ t ∈ Ioi s, ∫ ω, (X ω) ^ t ∂P = (f t).re) ∧
    (∀ x₀ ∈ Ioi s, ∀ n : ℕ,
      iteratedDeriv n (schwarzSymm f) (x₀ : ℂ) =
        ∫ ω, (Complex.log (X ω : ℂ)) ^ n * (X ω : ℂ) ^ (x₀ : ℂ) ∂P) := by
  let M : ℂ → ℂ := fun z ↦ ∫ ω, (X ω : ℂ) ^ z ∂P
  let g : ℂ → ℂ := schwarzSymm f
  have hM_an : AnalyticOnNhd ℂ M {z : ℂ | s < z.re} := by
    intro z hz
    obtain ⟨u, hsu, huz⟩ := exists_between hz
    have hu_lt : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ u) ∂P < ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable (hs_int u hsu).aestronglyMeasurable
        (hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le u)).mpr (hs_int u hsu) |>.lt_top
    exact analyticOnNhd_integral_rpow hX hX_unit hu_lt z huz
  let O : Set ℂ := {z : ℂ | AnalyticAt ℂ g z ∧ s < z.re}
  have hO_open : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hgz, hsz⟩
    exact Filter.inter_mem hgz.eventually_analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsz)
  have hIoi_sub : Complex.ofReal '' Ioi s ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨analyticAt_schwarzSymm_ofReal (hf (t : ℂ) (hU t (has.trans_lt ht))), by simpa using ht⟩
  let z₀ : ℂ := (((b + c) / 2 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Complex.ofReal '' Ioi s :=
    ⟨(b + c) / 2, mem_Ioi.mpr (by linarith), rfl⟩
  let C : Set ℂ := connectedComponentIn O z₀
  have hC_sub : C ⊆ O := connectedComponentIn_subset O z₀
  have hC_open : IsOpen C := hO_open.connectedComponentIn
  have hIoi_sub_C : Complex.ofReal '' Ioi s ⊆ C :=
    (isPreconnected_Ioi.image Complex.ofReal
      Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn hz₀_mem hIoi_sub
  have hg_an : AnalyticOnNhd ℂ g C := fun z hz ↦ (hC_sub hz).1
  have hM_an_C : AnalyticOnNhd ℂ M C := hM_an.mono fun z hz ↦ (hC_sub hz).2
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, M z = g z := by
    have hreal : ∀ᶠ t : ℝ in 𝓝[≠] ((b + c) / 2), M (t : ℂ) = g (t : ℂ) := by
      have hmid : (b + c) / 2 ∈ Ioo b c := ⟨by linarith, by linarith⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmid)] with t ht
      dsimp only [M, g]
      rw [schwarzSymm_ofReal, ← (hmatch t ht).2, ← integral_complex_ofReal]
      exact integral_congr_ae <| hX_unit.mono fun ω hω ↦
        (Complex.ofReal_cpow hω.1.le t).symm
    refine (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin ?_).frequently
      hreal.frequently
    intro x hx
    exact mt Complex.ofReal_injective.eq_iff.mp hx
  have heq_C : EqOn M g C :=
    hM_an_C.eqOn_of_preconnected_of_frequently_eq hg_an isPreconnected_connectedComponentIn
      (hIoi_sub_C hz₀_mem) hfreq
  refine ⟨fun t ht ↦ ?_, fun x₀ hx₀ n ↦ ?_⟩
  · have hEq := heq_C (hIoi_sub_C ⟨t, ht, rfl⟩)
    dsimp only [M, g] at hEq
    rw [schwarzSymm_ofReal] at hEq
    have hM_real : (∫ ω, (X ω : ℂ) ^ (t : ℂ) ∂P) = ((∫ ω, (X ω) ^ t ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae <| hX_unit.mono fun ω hω ↦ (Complex.ofReal_cpow hω.1.le t).symm
    rw [hM_real] at hEq
    exact Complex.ofReal_injective hEq
  · have hEq_ev : g =ᶠ[𝓝 (x₀ : ℂ)] M :=
      Filter.eventually_of_mem (hC_open.mem_nhds (hIoi_sub_C ⟨x₀, hx₀, rfl⟩)) fun z hz ↦
        (heq_C hz).symm
    rw [hEq_ev.iteratedDeriv_eq n]
    obtain ⟨u, hsu, hux₀⟩ := exists_between hx₀
    have hu_lt : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ u) ∂P < ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable (hs_int u hsu).aestronglyMeasurable
        (hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le u)).mpr (hs_int u hsu) |>.lt_top
    have hre_gt : u < ((x₀ : ℂ)).re := by simpa using hux₀
    exact iteratedDeriv_integral_rpow hX hX_unit hu_lt hre_gt n

private lemma exists_lt_integrable_rpow_of_analyticAt {X : Ω → ℝ} {a tStar : ℝ} {f : ℂ → ℂ}
    (hX : AEMeasurable X P) (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (ha_lt : a < tStar) (han_tStar : AnalyticAt ℂ (schwarzSymm f) (tStar : ℂ))
    (htStar_int : ∀ t ∈ Ioi tStar, Integrable (fun ω ↦ (X ω) ^ t) P)
    (hderiv_eq : ∀ x₀ ∈ Ioi tStar, ∀ n : ℕ,
      iteratedDeriv n (schwarzSymm f) (x₀ : ℂ) =
        ∫ ω, (Complex.log (X ω : ℂ)) ^ n * (X ω : ℂ) ^ (x₀ : ℂ) ∂P) :
    ∃ lam ∈ Ioo a tStar, Integrable (fun ω ↦ (X ω) ^ lam) P := by
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff.mp han_tStar.eventually_analyticAt
  let δ : ℝ := min (ρ / 3) (tStar - a)
  have hδ_pos : 0 < δ := lt_min (by positivity) (sub_pos.mpr ha_lt)
  let x₀ : ℝ := tStar + δ / 2
  let lam : ℝ := tStar - δ / 2
  have hx₀_gt : tStar < x₀ := by dsimp only [x₀]; linarith
  have hlam_gt : a < lam := by
    dsimp only [lam, δ]; linarith [min_le_right (ρ / 3) (tStar - a)]
  have hlam_lt : lam < tStar := by dsimp only [lam]; linarith
  let R : ℝ≥0 := ⟨3 * δ / 2, by positivity⟩
  have hR_pos : (0 : ℝ≥0) < R := by exact_mod_cast (by positivity : (0 : ℝ) < 3 * δ / 2)
  have hball_sub : Metric.closedBall (x₀ : ℂ) R ⊆ Metric.ball (tStar : ℂ) ρ := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have hdist_x₀ : dist (x₀ : ℂ) (tStar : ℂ) = δ / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show x₀ - tStar = δ / 2 by dsimp only [x₀]; ring, abs_of_pos (half_pos hδ_pos)]
    have hR_val : (R : ℝ) = 3 * δ / 2 := rfl
    have hδ_le : δ ≤ ρ / 3 := min_le_left _ _
    calc dist z (tStar : ℂ) ≤ dist z (x₀ : ℂ) + dist (x₀ : ℂ) (tStar : ℂ) :=
          dist_triangle _ _ _
      _ ≤ 3 * δ / 2 + δ / 2 := by rw [hdist_x₀, ← hR_val]; exact add_le_add_left hz _
      _ = 2 * δ := by ring
      _ < ρ := by linarith
  have hdiff_cb : DifferentiableOn ℂ (schwarzSymm f) (Metric.closedBall (x₀ : ℂ) R) :=
    fun z hz ↦ (hρ_ball (hball_sub hz)).differentiableAt.differentiableWithinAt
  have hps := hdiff_cb.hasFPowerSeriesOnBall hR_pos
  have hy_mem : ((lam - x₀ : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
      show lam - x₀ = -δ by dsimp only [lam, x₀]; ring, abs_neg, abs_of_pos hδ_pos]
    change δ < 3 * δ / 2
    linarith
  have hsumC : HasSum
      (fun n : ℕ ↦ (n ! : ℂ)⁻¹ * (((lam - x₀ : ℝ) : ℂ) ^ n *
        iteratedDeriv n (schwarzSymm f) (x₀ : ℂ)))
      (schwarzSymm f ((x₀ : ℂ) + ((lam - x₀ : ℝ) : ℂ))) := by
    refine (hps.hasSum_iteratedFDeriv hy_mem).congr_fun fun n ↦ ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_re : Summable
      (fun n : ℕ ↦ ∫ ω, (δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀ ∂P) := by
    refine (Complex.reCLM.hasSum hsumC).summable.congr fun n ↦ ?_
    rw [Complex.reCLM_apply, hderiv_eq x₀ hx₀_gt n]
    have hterm_eq :
        (n ! : ℂ)⁻¹ * (((lam - x₀ : ℝ) : ℂ) ^ n *
          ∫ ω, (Complex.log (X ω : ℂ)) ^ n * (X ω : ℂ) ^ (x₀ : ℂ) ∂P) =
        Complex.ofReal
          (∫ ω, (δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀ ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_complex_ofReal]
      refine integral_congr_ae <| hX_unit.mono fun ω hω ↦ ?_
      dsimp only
      rw [← Complex.ofReal_log hω.1.le, ← Complex.ofReal_cpow hω.1.le x₀,
        show lam - x₀ = -δ by dsimp only [lam, x₀]; ring]
      push_cast
      have hneg : ((-δ : ℂ) ^ n) * ((Real.log (X ω) : ℂ) ^ n) =
          (δ : ℂ) ^ n * (-(Real.log (X ω) : ℂ)) ^ n := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      set w : ℂ := (((X ω) ^ x₀ : ℝ) : ℂ)
      calc (n ! : ℂ)⁻¹ * ((-δ : ℂ) ^ n * ((Real.log (X ω) : ℂ) ^ n * w))
        _ = (n ! : ℂ)⁻¹ * (((-δ : ℂ) ^ n * (Real.log (X ω) : ℂ) ^ n) * w) := by ring
        _ = (n ! : ℂ)⁻¹ * (((δ : ℂ) ^ n * (-(Real.log (X ω) : ℂ)) ^ n) * w) := by rw [hneg]
        _ = (δ : ℂ) ^ n / (n ! : ℂ) * (-(Real.log (X ω) : ℂ)) ^ n * w := by ring
    rw [hterm_eq, Complex.ofReal_re]
  have hgn_int (n : ℕ) :
      Integrable (fun ω ↦ (δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀) P := by
    obtain ⟨u, htu, hux₀⟩ := exists_between hx₀_gt
    have hu_lt : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ u) ∂P < ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable (htStar_int u htu).aestronglyMeasurable
        (hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le u)).mpr (htStar_int u htu) |>.lt_top
    have hre_gt : u < ((x₀ : ℂ)).re := by simpa using hux₀
    have hC := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
      (Ioi_subset_interior_integrableExpSet_log hX hX_unit hu_lt hre_gt) n
    have hR : Integrable (fun ω ↦ (-Real.log (X ω)) ^ n * (X ω) ^ x₀) P := by
      refine hC.norm.mono'
        (((hX.log.neg.pow_const n).mul (hX.pow_const x₀)).aestronglyMeasurable)
        (hX_unit.mono fun ω hω ↦ ?_)
      have hlog_nn : 0 ≤ -Real.log (X ω) := neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2)
      have hnorm_lhs :
          ‖(-Real.log (X ω)) ^ n * (X ω) ^ x₀‖ = (-Real.log (X ω)) ^ n * (X ω) ^ x₀ :=
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlog_nn n) (Real.rpow_nonneg hω.1.le x₀))
      have hnorm_rhs :
          ‖(Real.log (X ω) : ℂ) ^ n * Complex.exp ((x₀ : ℂ) * (Real.log (X ω) : ℂ))‖ =
            (-Real.log (X ω)) ^ n * (X ω) ^ x₀ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_neg,
          abs_of_nonneg hlog_nn, Complex.norm_exp]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, mul_zero, sub_zero]
        rw [mul_comm x₀, ← Real.rpow_def_of_pos hω.1]
      rw [hnorm_lhs, hnorm_rhs]
    simpa [mul_assoc] using hR.const_mul (δ ^ n / (n ! : ℝ))
  have hgn_nn (n : ℕ) :
      0 ≤ᵐ[P] fun ω ↦ (δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀ :=
    hX_unit.mono fun ω hω ↦ by
      have hlog_nn : 0 ≤ -Real.log (X ω) := neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2)
      have hpow_nn : 0 ≤ (X ω) ^ x₀ := Real.rpow_nonneg hω.1.le x₀
      positivity
  have hlint_lam : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ lam) ∂P < ∞ := by
    have hpw : ∀ᵐ ω ∂P, ENNReal.ofReal ((X ω) ^ lam) =
        ∑' n : ℕ, ENNReal.ofReal
          ((δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀) := by
      filter_upwards [hX_unit] with ω hω
      have hlog_nn : 0 ≤ -Real.log (X ω) := neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2)
      have hexp_sum : HasSum (fun n : ℕ ↦ (δ * -Real.log (X ω)) ^ n / (n ! : ℝ))
          (Real.exp (δ * -Real.log (X ω))) := by
        simpa [Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (δ * -Real.log (X ω))
      have hterm_sum : HasSum
          (fun n : ℕ ↦ (δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀)
          ((X ω) ^ lam) := by
        have hm := hexp_sum.mul_right ((X ω) ^ x₀)
        have hrhs : Real.exp (δ * -Real.log (X ω)) * (X ω) ^ x₀ = (X ω) ^ lam := by
          rw [Real.rpow_def_of_pos hω.1, Real.rpow_def_of_pos hω.1, ← Real.exp_add]
          congr 1; dsimp only [lam, x₀]; ring
        rw [hrhs] at hm
        exact hm.congr_fun fun n ↦ by rw [mul_pow]; ring
      rw [← hterm_sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
        have hpow_nn : 0 ≤ (X ω) ^ x₀ := Real.rpow_nonneg hω.1.le x₀
        positivity) hterm_sum.summable]
    rw [lintegral_congr_ae hpw, lintegral_tsum fun n ↦ (hgn_int n).aemeasurable.ennreal_ofReal]
    have hterm_lint (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀) ∂P =
          ENNReal.ofReal
            (∫ ω, (δ ^ n / (n ! : ℝ)) * (-Real.log (X ω)) ^ n * (X ω) ^ x₀ ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hgn_int n) (hgn_nn n)).symm
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg_of_ae (hgn_nn n)) hsum_re]
    exact ENNReal.ofReal_lt_top
  refine ⟨lam, ⟨hlam_gt, hlam_lt⟩, ?_⟩
  exact (lintegral_ofReal_ne_top_iff_integrable (hX.pow_const lam).aestronglyMeasurable
    (hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le lam)).mp hlint_lam.ne

/-- **Landau's analytic continuation theorem for Mellin transforms**: if `0 < X ≤ 1` a.e.,
`f` is complex-analytic on a set `U` containing `(a, ∞)`, and `∫ ω, (X ω) ^ t ∂P = (f t).re`
with `Integrable (fun ω ↦ (X ω) ^ t) P` on a nonempty subinterval `(b, c)` (`a < b < c`), then
integrability and the identity `∫ ω, (X ω) ^ t ∂P = (f t).re` extend to all `t ∈ (a, ∞)`. -/
theorem integral_rpow_eq_of_analyticOn {X : Ω → ℝ} {a b c : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1)
    (hab : a < b) (hbc : b < c)
    (hU : ∀ t ∈ Ioi a, (t : ℂ) ∈ U)
    (hf : AnalyticOnNhd ℂ f U)
    (hmatch : ∀ t ∈ Ioo b c,
      Integrable (fun ω ↦ (X ω) ^ t) P ∧ ∫ ω, (X ω) ^ t ∂P = (f t).re) :
    ∀ t ∈ Ioi a, Integrable (fun ω ↦ (X ω) ^ t) P ∧ ∫ ω, (X ω) ^ t ∂P = (f t).re := by
  have hX : AEMeasurable X P :=
    aemeasurable_of_integrable_rpow_Ioo hX_unit hbc fun t ht ↦ (hmatch t ht).1
  let S : Set ℝ := {t : ℝ | a < t ∧ Integrable (fun ω ↦ (X ω) ^ t) P}
  have hS_ne : S.Nonempty :=
    ⟨(b + c) / 2, by linarith, (hmatch ((b + c) / 2) ⟨by linarith, by linarith⟩).1⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.le⟩
  let tStar : ℝ := sInf S
  have ha_le : a ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1.le
  have htStar_le_b : tStar ≤ b := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let u : ℝ := min ((b + c) / 2) (b + ε)
    have hu_mem : u ∈ Ioo b c := ⟨lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith)⟩
    have hu_S : u ∈ S := ⟨hab.trans hu_mem.1, (hmatch u hu_mem).1⟩
    exact (csInf_le hS_bdd hu_S).trans (min_le_right _ _)
  have htStar_int : ∀ t ∈ Ioi tStar, Integrable (fun ω ↦ (X ω) ^ t) P := by
    intro t ht
    obtain ⟨u, huS, hut⟩ := exists_lt_of_csInf_lt hS_ne ht
    have hu_lt : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ u) ∂P < ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable huS.2.aestronglyMeasurable
        (hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le u)).mpr huS.2 |>.lt_top
    exact integrable_rpow_of_le hX hX_unit hu_lt hut.le
  have htStar_eq_a : tStar = a := by
    by_contra hne
    have ha_lt : a < tStar := lt_of_le_of_ne ha_le (Ne.symm hne)
    have hderiv_eq :=
      (eq_iteratedDeriv_on_Ioi hX hX_unit ha_le htStar_le_b hbc hU hf hmatch htStar_int).2
    have han_tStar : AnalyticAt ℂ (schwarzSymm f) (tStar : ℂ) :=
      analyticAt_schwarzSymm_ofReal (hf (tStar : ℂ) (hU tStar ha_lt))
    obtain ⟨lam, ⟨hlam_gt, hlam_lt⟩, hlam_int⟩ :=
      exists_lt_integrable_rpow_of_analyticAt hX hX_unit ha_lt han_tStar htStar_int hderiv_eq
    exact (csInf_le hS_bdd ⟨hlam_gt, hlam_int⟩).not_gt hlam_lt
  have ha_int : ∀ t ∈ Ioi a, Integrable (fun ω ↦ (X ω) ^ t) P := by
    rwa [htStar_eq_a] at htStar_int
  have ha_eq :=
    (eq_iteratedDeriv_on_Ioi hX hX_unit le_rfl hab.le hbc hU hf hmatch ha_int).1
  exact fun t ht ↦ ⟨ha_int t ht, ha_eq t ht⟩

end LandauContinuation

section PoleDivergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Pole blow-up divergence for Mellin transforms**: if `0 < X ≤ 1` a.e. and
`∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P = ENNReal.ofReal (g t)` on `(lam₀, lam₁)` with
`g t → +∞` as `t → lam₀⁺`, then `∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P = ∞` for every `t ≤ lam₀`. -/
theorem lintegral_rpow_eq_top_of_tendsto_atTop {X : Ω → ℝ} {g : ℝ → ℝ} {lam₀ lam₁ : ℝ}
    (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1) (hlam : lam₀ < lam₁)
    (hmatch : ∀ t ∈ Ioo lam₀ lam₁,
      ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P = ENNReal.ofReal (g t))
    (htend : Tendsto g (𝓝[>] lam₀) atTop) {t : ℝ} (ht : t ≤ lam₀) :
    ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P = ∞ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  have hev_Ioo : ∀ᶠ s in 𝓝[>] lam₀, s ∈ Ioo lam₀ lam₁ :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlam))
  have hev_gt : ∀ᶠ s in 𝓝[>] lam₀, (b : ℝ) < g s :=
    htend.eventually (Filter.eventually_gt_atTop (b : ℝ))
  obtain ⟨s, hs_Ioo, hs_gt⟩ := (hev_Ioo.and hev_gt).exists
  have hts : t ≤ s := ht.trans hs_Ioo.1.le
  have hmono : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ s) ∂P ≤ ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P :=
    lintegral_mono_ae <| hX_unit.mono fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hω.1 hω.2 hts)
  calc (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ < ENNReal.ofReal (g s) :=
        (ENNReal.ofReal_lt_ofReal_iff (b.coe_nonneg.trans_lt hs_gt)).mpr hs_gt
    _ = ∫⁻ ω, ENNReal.ofReal ((X ω) ^ s) ∂P := (hmatch s hs_Ioo).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P := hmono

/-- Under the pole blow-up hypotheses of `lintegral_rpow_eq_top_of_tendsto_atTop`,
`ω ↦ (X ω) ^ t` fails to be integrable for every `t ≤ lam₀`. -/
theorem not_integrable_rpow_of_tendsto_atTop {X : Ω → ℝ} {g : ℝ → ℝ} {lam₀ lam₁ : ℝ}
    (hX_unit : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω ≤ 1) (hlam : lam₀ < lam₁)
    (hmatch : ∀ t ∈ Ioo lam₀ lam₁,
      ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P = ENNReal.ofReal (g t))
    (htend : Tendsto g (𝓝[>] lam₀) atTop) {t : ℝ} (ht : t ≤ lam₀) :
    ¬ Integrable (fun ω ↦ (X ω) ^ t) P := by
  intro hint
  have hne : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ t) ∂P ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
      (hX_unit.mono fun ω hω ↦ Real.rpow_nonneg hω.1.le t)).mpr hint
  exact hne (lintegral_rpow_eq_top_of_tendsto_atTop hX_unit hlam hmatch htend ht)

end PoleDivergence

section LebesgueExample

/-- On `(0, 1)` with Lebesgue measure, `x ↦ x ^ t` is integrable for all `t > -1` with integral
`(t + 1)⁻¹`. -/
theorem integral_rpow_volume_Ioo_zero_one {t : ℝ} (ht : -1 < t) :
    Integrable (fun x : ℝ ↦ x ^ t) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ t = (t + 1)⁻¹ := by
  have hunit : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < x ∧ x ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hU : ∀ s ∈ Ioi (-1 : ℝ), (s : ℂ) ∈ {z : ℂ | z + 1 ≠ 0} := by
    intro s hs; simp only [mem_ofPred_eq]; exact_mod_cast (by linarith [mem_Ioi.mp hs] : s + 1 ≠ 0)
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z + 1)⁻¹) {z : ℂ | z + 1 ≠ 0} :=
    fun z hz ↦ (analyticAt_id.add analyticAt_const).inv hz
  have hmatch : ∀ s ∈ Ioo (0 : ℝ) 1,
      Integrable (fun x : ℝ ↦ x ^ s) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ s = (((s : ℂ) + 1)⁻¹).re := by
    intro s hs
    have hint_Ioc : IntegrableOn (fun x : ℝ ↦ x ^ s) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hs.1] : -1 < s)).1
    have hint_Ioo : Integrable (fun x : ℝ ↦ x ^ s) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hint_Ioc.mono_set Ioo_subset_Ioc_self
    refine ⟨hint_Ioo, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith [hs.1] : -1 < s)),
      Real.one_rpow, Real.zero_rpow (by linarith [hs.1] : s + 1 ≠ 0), sub_zero, one_div]
    have hcast : (((s : ℂ) + 1)⁻¹) = (((s + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hres := integral_rpow_eq_of_analyticOn hunit (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1) hU hf hmatch t ht
  refine ⟨hres.1, ?_⟩
  have hcast : (((t : ℂ) + 1)⁻¹) = (((t + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hres.2, hcast, Complex.ofReal_re]

/-- On `(0, 1)` with Lebesgue measure, `∫⁻ x in Ioo 0 1, ENNReal.ofReal (x ^ t) = ∞` for every
`t ≤ -1`. -/
theorem lintegral_rpow_volume_Ioo_zero_one_eq_top {t : ℝ} (ht : t ≤ -1) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ t) = ∞ := by
  have hunit : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < x ∧ x ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hmatch : ∀ s ∈ Ioo (-1 : ℝ) 0,
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ s) = ENNReal.ofReal ((s + 1)⁻¹) := by
    intro s hs
    have h := integral_rpow_volume_Ioo_zero_one hs.1
    rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1
      (hunit.mono fun x hx ↦ Real.rpow_nonneg hx.1.le s)]
  have htend : Tendsto (fun s : ℝ ↦ (s + 1)⁻¹) (𝓝[>] (-1 : ℝ)) atTop := by
    have hadd : Tendsto (fun s : ℝ ↦ s + 1) (𝓝[>] (-1 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : (-1 : ℝ) + 1 = 0 := by ring
        rw [← h0]
        exact (continuous_id.add continuous_const).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [mem_Ioi] at hs ⊢; linarith
    exact tendsto_inv_nhdsGT_zero.comp hadd
  exact lintegral_rpow_eq_top_of_tendsto_atTop hunit (by norm_num : (-1 : ℝ) < 0) hmatch htend ht

/-- On `(0, 1)` with Lebesgue measure, `x ↦ x ^ t` is not integrable for any `t ≤ -1`. -/
theorem not_integrable_rpow_volume_Ioo_zero_one {t : ℝ} (ht : t ≤ -1) :
    ¬ Integrable (fun x : ℝ ↦ x ^ t) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  intro hint
  have hunit : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < x ∧ x ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hne := (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
    (hunit.mono fun x hx ↦ Real.rpow_nonneg hx.1.le t)).mpr hint
  exact hne (lintegral_rpow_volume_Ioo_zero_one_eq_top ht)

end LebesgueExample

end MeasureTheory
