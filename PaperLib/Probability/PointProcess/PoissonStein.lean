module

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.PointProcess.DifferenceCalculus
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Stein Normal Approximation and Quantitative Lyapunov CLT for Poisson Functionals

This module develops quantitative `1`-Wasserstein normal approximation bounds and Lyapunov central
limit theorems for centered first-chaos linear functionals and shot-noise fields of Poisson random
measures on arbitrary measurable state spaces `(X, 𝒳)` with sigma-finite intensity measures `Λ`.

Combining the `C¹` and `(2 * L)`-Lipschitz-derivative regularity of Charles Stein's canonical
normal ODE solution `ProbabilityTheory.normalSteinSol` with the forward Slivnyak–Mecke insertion
identity `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke` and Kantorovich–Rubinstein
duality `TauCeti.wassersteinEDist_one_eq_iSup` yields the third-moment normal approximation bound
`W₁(P_W, N(0, 1)) ≤ σ⁻³ ∫ |g|³ dΛ` without requiring second-differentiability of Stein solutions or
any topological or non-atomicity assumption on `X` or `Λ`.

## Main declarations

- `TauCeti.Probability.IsPoissonRandomMeasure.integrable_lipschitzWith_linear`,
  `TauCeti.Probability.IsPoissonRandomMeasure.abs_integral_sub_gaussianReal_linear_le`:
  `L¹(P)` integrability and unit-variance `1`-Lipschitz Stein test-function bound
  `|∫ h(W) dP - ∫ h dN(0, 1)| ≤ ∫ |g|³ dΛ`.
- `TauCeti.Probability.IsPoissonRandomMeasure.wassersteinEDist_linear_le`,
  `TauCeti.Probability.IsPoissonRandomMeasure.wassersteinEDist_standardized_linear_le`,
  `TauCeti.Probability.IsPoissonRandomMeasure.wassersteinEDist_standardized_shotNoise_le`,
  `TauCeti.Probability.IsPoissonRandomMeasure.wassersteinEDist_smul_linear_le`:
  unit-variance, general positive-variance, shot-noise, and growing-intensity `t • Λ`
  `1`-Wasserstein normal approximation bounds.
- `TauCeti.Probability.tendsto_wassersteinEDist_poisson_linear_clt`,
  `TauCeti.Probability.tendsto_wassersteinEDist_poisson_smul_clt`,
  `TauCeti.Probability.tendsto_wassersteinEDist_poisson_smul_real_clt`:
  quantitative Lyapunov `1`-Wasserstein central limit theorems along arbitrary filters and in the
  high-intensity regime `t → ∞` (indexed over `ℝ≥0` and `ℝ`).
- `TauCeti.Probability.exists_poisson_stein_wasserstein_bound_real`:
  nontrivial domain-authentic witness on `ℝ` exhibiting a centered unit-variance Poisson window
  count `W` with `0 < W₁(P_W, N(0, 1)) ≤ 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-! ### Taylor remainder for normal Stein solutions and bounded-test Mecke identity -/

section Helpers

/-- Elementary first-order Taylor remainder bound for `normalSteinSol h` when `h : ℝ → ℝ` is
`1`-Lipschitz, obtained via `ψ(t) = (t - w)² - ε (φ(t) - φ(w) - (t - w) φ'(w))` using only `C¹`
regularity and the `2`-Lipschitz property of `deriv (normalSteinSol h)`. -/
private lemma abs_normalSteinSol_add_sub_le_sq {h : ℝ → ℝ} (hh : LipschitzWith 1 h)
    (w y : ℝ) :
    |normalSteinSol h (w + y) - normalSteinSol h w - y * deriv (normalSteinSol h) w| ≤ y ^ 2 := by
  let φ : ℝ → ℝ := normalSteinSol h
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable_one
  have hd_lip (t : ℝ) : |deriv φ t - deriv φ w| ≤ 2 * |t - w| := by
    simpa only [φ, NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hh t w
  have haux (ε : ℝ) (hε : |ε| ≤ 1) :
      0 ≤ y ^ 2 - ε * (φ (w + y) - φ w - y * deriv φ w) := by
    let ψ : ℝ → ℝ := fun t ↦ (t - w) ^ 2 - ε * (φ t - φ w - (t - w) * deriv φ w)
    have hψ_hd (t : ℝ) : HasDerivAt ψ (2 * (t - w) - ε * (deriv φ t - deriv φ w)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - w) 1 t := (hasDerivAt_id' t).sub_const w
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - w) ^ 2) (2 * (t - w)) t := by
        simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
          (hasDerivAt_pow 2 (t - w)).comp t hlin
      have h2 : HasDerivAt (fun s : ℝ ↦ φ s - φ w - (s - w) * deriv φ w)
          (deriv φ t - deriv φ w) t :=
        (((hφ_diff t).hasDerivAt.sub_const (φ w)).sub
          (hlin.mul_const (deriv φ w))).congr_deriv (by ring)
      exact h1.sub (h2.const_mul ε)
    have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_hd t).differentiableAt
    have herr (t : ℝ) : |ε * (deriv φ t - deriv φ w)| ≤ 2 * |t - w| := by
      rw [abs_mul]
      calc |ε| * |deriv φ t - deriv φ w|
          ≤ 1 * (2 * |t - w|) := mul_le_mul hε (hd_lip t) (abs_nonneg _) zero_le_one
        _ = 2 * |t - w| := one_mul _
    rcases le_total 0 y with hy | hy
    · have hmono : MonotoneOn ψ (Ici w) :=
        monotoneOn_of_deriv_nonneg (convex_Ici w) hψ_diff.continuous.continuousOn
          hψ_diff.differentiableOn fun t ht ↦ by
            rw [interior_Ici] at ht; rw [(hψ_hd t).deriv]
            have hle := (le_abs_self _).trans (herr t)
            rw [abs_of_nonneg (sub_nonneg.mpr ht.le)] at hle; linarith
      have h0 : ψ w ≤ ψ (w + y) := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith))
        (by linarith)
      dsimp only [ψ] at h0; linarith
    · have hanti : AntitoneOn ψ (Iic w) :=
        antitoneOn_of_deriv_nonpos (convex_Iic w) hψ_diff.continuous.continuousOn
          hψ_diff.differentiableOn fun t ht ↦ by
            rw [interior_Iic] at ht; rw [(hψ_hd t).deriv]
            have hle := (neg_le_abs _).trans (herr t)
            rw [abs_of_nonpos (sub_nonpos.mpr ht.le)] at hle; linarith
      have h0 : ψ w ≤ ψ (w + y) := hanti (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl)
        (by linarith)
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [haux (-1) (by norm_num)], by linarith [haux 1 (by norm_num)]⟩

/-- Everywhere Giry-measurable representative of `(∫ x, g x ∂ν) - ∫ x, g x ∂Λ` defined via real
parts of extended Lebesgue integrals of `g⁺` and `g⁻`. -/
private def measLinearCentered {X : Type*} [MeasurableSpace X] (Λ : Measure X) (g : X → ℝ)
    (ν : Measure X) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν).toReal -
    (∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν).toReal - ∫ x, g x ∂Λ

private lemma measurable_measLinearCentered {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) {g : X → ℝ} (hg : Measurable g) :
    Measurable (measLinearCentered Λ g) := by
  have hm1 : Measurable fun ν : Measure X ↦ (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν).toReal :=
    (Measure.measurable_lintegral (hg.max measurable_const).ennreal_ofReal).ennreal_toReal
  have hm2 : Measurable fun ν : Measure X ↦ (∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν).toReal :=
    (Measure.measurable_lintegral (hg.neg.max measurable_const).ennreal_ofReal).ennreal_toReal
  exact (hm1.sub hm2).sub measurable_const

private lemma measLinearCentered_eq_of_integrable {X : Type*} [MeasurableSpace X]
    {Λ ν : Measure X} {g : X → ℝ} (hg : Measurable g) (hν : Integrable g ν) :
    measLinearCentered Λ g ν = (∫ x, g x ∂ν) - ∫ x, g x ∂Λ := by
  have hp : Integrable (fun x ↦ max (g x) 0) ν := hν.pos_part
  have hn : Integrable (fun x ↦ max (-g x) 0) ν := hν.neg_part
  have hp_eq : (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν).toReal = ∫ x, max (g x) 0 ∂ν :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hg.max measurable_const).aestronglyMeasurable).symm
  have hn_eq : (∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν).toReal = ∫ x, max (-g x) 0 ∂ν :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hg.neg.max measurable_const).aestronglyMeasurable).symm
  dsimp only [measLinearCentered]
  rw [hp_eq, hn_eq, ← integral_sub hp hn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ max_zero_sub_max_neg_zero_eq_self (g x))

private lemma measLinearCentered_add_dirac {X : Type*} [MeasurableSpace X]
    {Λ ν : Measure X} {g : X → ℝ} (hg : Measurable g) (hν : Integrable g ν) (x : X) :
    measLinearCentered Λ g (ν + Measure.dirac x) = ((∫ z, g z ∂ν) - ∫ z, g z ∂Λ) + g x := by
  have hdir : Integrable g (Measure.dirac x) :=
    integrable_dirac' hg.stronglyMeasurable eNorm_lt_top
  rw [measLinearCentered_eq_of_integrable hg (hν.add_measure hdir),
    integral_add_measure hν hdir, integral_dirac' g x hg.stronglyMeasurable]
  ring

/-- Signed Mecke identity for `(∫ x, g x ∂N ω) * φ (W ω)` with bounded measurable `φ : ℝ → ℝ` and
`g ∈ L¹(Λ)` under a Poisson random measure `N` of sigma-finite intensity `Λ`. -/
private lemma integral_mul_bounded_mecke {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) {B : ℝ} (hφB : ∀ r, |φ r| ≤ B) :
    Integrable (fun ω ↦ (∫ x, g x ∂N ω) * φ ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ)) P ∧
      Integrable (fun x ↦ g x * ∫ ω, φ ((∫ z, g z ∂N ω) - ∫ z, g z ∂Λ + g x) ∂P) Λ ∧
      ∫ ω, (∫ x, g x ∂N ω) * φ ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) ∂P =
        ∫ x, g x * (∫ ω, φ ((∫ z, g z ∂N ω) - ∫ z, g z ∂Λ + g x) ∂P) ∂Λ := by
  let := hp.isProbabilityMeasure
  let u : X × Measure X → ℝ := fun p ↦ g p.1 * φ (measLinearCentered Λ g p.2)
  have hu_m : Measurable u :=
    (hg.comp measurable_fst).mul ((hφ_m.comp (measurable_measLinearCentered Λ hg)).comp
      measurable_snd)
  have hf_m : Measurable fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1) :=
    hu_m.comp (measurable_fst.prodMk
      ((hp.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
  have hf_int : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    ((hint.norm.mul_const B).comp_fst P).mono' hf_m.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        simp only [u, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hφB _) (abs_nonneg (g p.1)))
  obtain ⟨_, hint_lhs_u, hmecke⟩ := hp.integral_mecke hu_m hf_int
  have hae_lhs : (fun ω ↦ ∫ x, u (x, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ (∫ x, g x ∂N ω) * φ ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) :=
    (hp.ae_integrable hg hint).mono fun ω hω ↦ by
      dsimp only [u]
      rw [integral_mul_const, measLinearCentered_eq_of_integrable hg hω]
  have hpt_rhs (x : X) : (∫ ω, u (x, N ω + Measure.dirac x) ∂P) =
      g x * ∫ ω, φ ((∫ z, g z ∂N ω) - ∫ z, g z ∂Λ + g x) ∂P := by
    dsimp only [u]
    rw [integral_const_mul]
    congr 1
    exact integral_congr_ae ((hp.ae_integrable hg hint).mono fun ω hω ↦
      congrArg φ (measLinearCentered_add_dirac hg hω x))
  refine ⟨hint_lhs_u.congr hae_lhs, hf_int.integral_prod_left.congr (ae_of_all _ hpt_rhs), ?_⟩
  rw [← integral_congr_ae hae_lhs, hmecke]
  exact integral_congr_ae (ae_of_all _ hpt_rhs)

private lemma aemeasurable_centered_linear {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    AEMeasurable (fun ω ↦ (∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) P :=
  ((measurable_measLinearCentered Λ hg).comp hp.measurable).aemeasurable.congr
    ((hp.ae_integrable hg hint).mono fun _ hω ↦ measLinearCentered_eq_of_integrable hg hω)

private lemma hasFiniteMoment_one_map_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW_int : Integrable W P) : TauCeti.HasFiniteMoment 1 (P.map W) := by
  have hW_ae : AEMeasurable W P := hW_int.aemeasurable
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW_ae 0]
  exact (memLp_congr_eNorm (measurable_edist_left.comp_aemeasurable hW_ae).aestronglyMeasurable
    hW_int.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)

private lemma hasFiniteMoment_one_gaussianReal_zero_one :
    TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
  simpa only [Measure.map_id] using
    hasFiniteMoment_one_map_of_integrable
      (integrable_gaussianReal_of_lipschitzWith LipschitzWith.id 0 1)

end Helpers

/-! ### Stein Normal Approximation for Linear and Shot-Noise Poisson Functionals -/

section SteinBounds

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- For a Poisson random measure `N` with intensity `Λ`, a measurable `Λ`-integrable kernel `g`,
and an `L`-Lipschitz function `h : ℝ → ℝ`, the composed centered linear functional
`ω ↦ h ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ)` is `P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_lipschitzWith_linear
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    Integrable (fun ω ↦ h ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ)) P := by
  let := hp.isProbabilityMeasure
  let W : Ω → ℝ := fun ω ↦ (∫ x, g x ∂N ω) - ∫ x, g x ∂Λ
  have hW_int : Integrable W P :=
    ((hp.integrable_integral hg hint).sub (integrable_const _)).congr (ae_of_all _ fun _ ↦ rfl)
  have hW_ae : AEMeasurable W P := aemeasurable_centered_linear hp hg hint
  refine ((integrable_const |h 0|).add (hW_int.norm.const_mul (L : ℝ))).mono'
    (hh.continuous.measurable.comp_aemeasurable hW_ae).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hlip := hh.dist_le_mul (W ω) 0
  simp only [Real.dist_eq, sub_zero] at hlip
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (h (W ω)) (h 0)]

/-- **Unit-variance `1`-Lipschitz Stein normal approximation bound for linear Poisson functionals.**
If `N` is a Poisson random measure with sigma-finite intensity `Λ`, `g : X → ℝ` is measurable and
`Λ`-integrable with unit second moment `∫ x, g x ^ 2 ∂Λ = 1` and `∫ x, |g x| ^ 3 ∂Λ < ∞`, then for
every `1`-Lipschitz test function `h : ℝ → ℝ`,
`|(∫ ω, h ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) ∂P) - ∫ z, h z ∂gaussianReal 0 1| ≤ ∫ x, |g x| ^ 3 ∂Λ`.
-/
theorem IsPoissonRandomMeasure.abs_integral_sub_gaussianReal_linear_le [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    (hvar : ∫ x, g x ^ 2 ∂Λ = 1) (hint3 : Integrable (fun x ↦ |g x| ^ 3) Λ)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ ω, h ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) ∂P) - ∫ z, h z ∂gaussianReal 0 1| ≤
      ∫ x, |g x| ^ 3 ∂Λ := by
  let := hp.isProbabilityMeasure
  let W : Ω → ℝ := fun ω ↦ (∫ x, g x ∂N ω) - ∫ x, g x ∂Λ
  have hW_ae : AEMeasurable W P := aemeasurable_centered_linear hp hg hint
  have hg2 : Integrable (fun x ↦ g x ^ 2) Λ := by
    refine (hint.norm.add hint3).mono' (hg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x))]
    rcases le_or_gt |g x| 1 with hx | hx
    · have hsq : g x ^ 2 ≤ |g x| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (g x)]
      linarith [pow_nonneg (abs_nonneg (g x)) 3]
    · have hcu : g x ^ 2 ≤ |g x| ^ 3 := by
        rw [← sq_abs]
        nlinarith [sq_nonneg (|g x|)]
      linarith [abs_nonneg (g x)]
  let φ : ℝ → ℝ := normalSteinSol h
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hφ_m : Measurable φ := hφ_c1.continuous.measurable
  have hdφ_m : Measurable (deriv φ) := (hφ_c1.continuous_deriv le_rfl).measurable
  have hφ_bdd (r : ℝ) : |φ r| ≤ 1 := by
    simpa only [φ, NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hh r
  have hdφ_bdd (r : ℝ) : |deriv φ r| ≤ 1 := by
    simpa only [φ, NNReal.coe_one] using abs_deriv_normalSteinSol_le_of_lipschitzWith hh r
  have hhW_int : Integrable (fun ω ↦ h (W ω)) P := hp.integrable_lipschitzWith_linear hg hint hh
  have hφW_int : Integrable (fun ω ↦ φ (W ω)) P :=
    Integrable.of_bound (hφ_m.comp_aemeasurable hW_ae).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd (W ω))
  have hdφW_int : Integrable (fun ω ↦ deriv φ (W ω)) P :=
    Integrable.of_bound (hdφ_m.comp_aemeasurable hW_ae).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hdφ_bdd (W ω))
  obtain ⟨hNφ_int, hg_shift_int, hmecke⟩ := integral_mul_bounded_mecke hp hg hint hφ_m hφ_bdd
  let m : ℝ := ∫ x, g x ∂Λ
  have hWφ_int : Integrable (fun ω ↦ W ω * φ (W ω)) P := by
    refine (hNφ_int.sub (hφW_int.const_mul m)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, W, m]; ring
  have hstein : (∫ ω, h (W ω) ∂P) - ∫ z, h z ∂gaussianReal 0 1 =
      (∫ ω, deriv φ (W ω) ∂P) - ∫ ω, W ω * φ (W ω) ∂P := by
    calc (∫ ω, h (W ω) ∂P) - ∫ z, h z ∂gaussianReal 0 1
        = ∫ ω, (h (W ω) - ∫ z, h z ∂gaussianReal 0 1) ∂P := by
          rw [integral_sub hhW_int (integrable_const _), integral_const]; simp
      _ = ∫ ω, normalSteinOp φ (W ω) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦
            (normalSteinOp_normalSteinSol_of_lipschitzWith hh (W ω)).symm)
      _ = ∫ ω, (deriv φ (W ω) - W ω * φ (W ω)) ∂P := rfl
      _ = (∫ ω, deriv φ (W ω) ∂P) - ∫ ω, W ω * φ (W ω) ∂P := integral_sub hdφW_int hWφ_int
  have hWφ_eq : ∫ ω, W ω * φ (W ω) ∂P =
      ∫ x, g x * (∫ ω, (φ (W ω + g x) - φ (W ω)) ∂P) ∂Λ := by
    have hsub_x (x : X) : (∫ ω, φ (W ω + g x) ∂P) - ∫ ω, φ (W ω) ∂P =
        ∫ ω, (φ (W ω + g x) - φ (W ω)) ∂P := by
      have hshift_int : Integrable (fun ω ↦ φ (W ω + g x)) P :=
        Integrable.of_bound
          (hφ_m.comp_aemeasurable (hW_ae.add_const (g x))).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd _)
      exact (integral_sub hshift_int hφW_int).symm
    calc ∫ ω, W ω * φ (W ω) ∂P
        = ∫ ω, ((∫ x, g x ∂N ω) * φ (W ω) - m * φ (W ω)) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [W, m]; ring)
      _ = (∫ ω, (∫ x, g x ∂N ω) * φ (W ω) ∂P) - m * ∫ ω, φ (W ω) ∂P := by
          rw [integral_sub hNφ_int (hφW_int.const_mul m), integral_const_mul]
      _ = (∫ x, g x * (∫ ω, φ (W ω + g x) ∂P) ∂Λ) -
            ∫ x, g x * (∫ ω, φ (W ω) ∂P) ∂Λ := by
          rw [hmecke]; congr 1; dsimp only [m]; rw [← integral_mul_const]
      _ = ∫ x, (g x * (∫ ω, φ (W ω + g x) ∂P) - g x * (∫ ω, φ (W ω) ∂P)) ∂Λ :=
          (integral_sub hg_shift_int (hint.mul_const _)).symm
      _ = ∫ x, g x * (∫ ω, (φ (W ω + g x) - φ (W ω)) ∂P) ∂Λ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← mul_sub, hsub_x x]
  have hdφ_eq : ∫ ω, deriv φ (W ω) ∂P = ∫ x, g x ^ 2 * (∫ ω, deriv φ (W ω) ∂P) ∂Λ := by
    rw [integral_mul_const, hvar, one_mul]
  let R : X → ℝ := fun x ↦
    g x * ∫ ω, (φ (W ω + g x) - φ (W ω) - g x * deriv φ (W ω)) ∂P
  have hdiff_int : Integrable (fun x ↦ g x * (∫ ω, (φ (W ω + g x) - φ (W ω)) ∂P)) Λ := by
    refine (hg_shift_int.sub (hint.mul_const (∫ ω, φ (W ω) ∂P))).congr (ae_of_all _ fun x ↦ ?_)
    have hshift_int : Integrable (fun ω ↦ φ (W ω + g x)) P :=
      Integrable.of_bound
        (hφ_m.comp_aemeasurable (hW_ae.add_const (g x))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd _)
    simp only [Pi.sub_apply]
    change g x * (∫ ω, φ (W ω + g x) ∂P) - g x * (∫ ω, φ (W ω) ∂P) =
      g x * ∫ ω, (φ (W ω + g x) - φ (W ω)) ∂P
    rw [← mul_sub, integral_sub hshift_int hφW_int]
  have hR_eq_sub (x : X) :
      g x ^ 2 * (∫ ω, deriv φ (W ω) ∂P) - g x * (∫ ω, (φ (W ω + g x) - φ (W ω)) ∂P) = -R x := by
    have hshift_int : Integrable (fun ω ↦ φ (W ω + g x)) P :=
      Integrable.of_bound
        (hφ_m.comp_aemeasurable (hW_ae.add_const (g x))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd _)
    have h12 : Integrable (fun ω ↦ φ (W ω + g x) - φ (W ω)) P := hshift_int.sub hφW_int
    dsimp only [R]
    rw [integral_sub h12 (hdφW_int.const_mul (g x)), integral_const_mul]
    ring
  have hstein_R : (∫ ω, h (W ω) ∂P) - ∫ z, h z ∂gaussianReal 0 1 = -∫ x, R x ∂Λ := by
    rw [hstein, hdφ_eq, hWφ_eq, ← integral_sub (hg2.mul_const _) hdiff_int, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ hR_eq_sub)
  have hR_bound (x : X) : |R x| ≤ |g x| ^ 3 := by
    dsimp only [R]
    rw [abs_mul]
    have hinner : |∫ ω, (φ (W ω + g x) - φ (W ω) - g x * deriv φ (W ω)) ∂P| ≤ g x ^ 2 := by
      have hnorm := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun ω ↦ φ (W ω + g x) - φ (W ω) - g x * deriv φ (W ω)) (C := g x ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_normalSteinSol_add_sub_le_sq hh (W ω) (g x))
      simpa [Real.norm_eq_abs, probReal_univ] using hnorm
    calc |g x| * |∫ ω, (φ (W ω + g x) - φ (W ω) - g x * deriv φ (W ω)) ∂P|
        ≤ |g x| * g x ^ 2 := mul_le_mul_of_nonneg_left hinner (abs_nonneg (g x))
      _ = |g x| ^ 3 := by rw [← sq_abs]; ring
  have hR_int : Integrable R Λ :=
    ((hg2.mul_const (∫ ω, deriv φ (W ω) ∂P)).sub hdiff_int).neg.congr
      (ae_of_all _ fun x ↦ by simp [hR_eq_sub x])
  rw [hstein_R, abs_neg]
  calc |∫ x, R x ∂Λ|
      ≤ ∫ x, |R x| ∂Λ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R
    _ ≤ ∫ x, |g x| ^ 3 ∂Λ := integral_mono hR_int.norm hint3 hR_bound

/-- **Unit-variance `1`-Wasserstein normal approximation bound for linear Poisson functionals.**
For a Poisson random measure `N` with sigma-finite intensity `Λ` and a measurable kernel
`g ∈ L¹(Λ)` with `∫ x, g x ^ 2 ∂Λ = 1` and `∫ x, |g x| ^ 3 ∂Λ < ∞`, the law of
`W ω = (∫ x, g x ∂N ω) - ∫ x, g x ∂Λ` satisfies
`W₁(P.map W, gaussianReal 0 1) ≤ ENNReal.ofReal (∫ x, |g x| ^ 3 ∂Λ)`. -/
theorem IsPoissonRandomMeasure.wassersteinEDist_linear_le [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    (hvar : ∫ x, g x ^ 2 ∂Λ = 1) (hint3 : Integrable (fun x ↦ |g x| ^ 3) Λ) :
    TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (∫ x, g x ∂N ω) - ∫ x, g x ∂Λ)
      (gaussianReal 0 1) ≤ ENNReal.ofReal (∫ x, |g x| ^ 3 ∂Λ) := by
  let := hp.isProbabilityMeasure
  let W : Ω → ℝ := fun ω ↦ (∫ x, g x ∂N ω) - ∫ x, g x ∂Λ
  have hW_ae : AEMeasurable W P := aemeasurable_centered_linear hp hg hint
  have hW_int : Integrable W P :=
    ((hp.integrable_integral hg hint).sub (integrable_const _)).congr (ae_of_all _ fun _ ↦ rfl)
  let : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hW_ae MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := hasFiniteMoment_one_map_of_integrable hW_int
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) :=
    hasFiniteMoment_one_gaussianReal_zero_one
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW_ae hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hp.abs_integral_sub_gaussianReal_linear_le hg hint hvar hint3 hh)

/-- **Standardized `1`-Wasserstein normal approximation bound for positive-variance linear Poisson
functionals.** If `g ∈ L¹(Λ) ∩ L³(Λ)` has positive second moment `σ² = ∫ x, g x ^ 2 ∂Λ > 0`,
then the standardized functional `((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) / √(∫ x, g x ^ 2 ∂Λ)` satisfies
`W₁ ≤ σ⁻³ ∫ x, |g x| ^ 3 ∂Λ`. -/
theorem IsPoissonRandomMeasure.wassersteinEDist_standardized_linear_le [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    (hint3 : Integrable (fun x ↦ |g x| ^ 3) Λ) (hpos : 0 < ∫ x, g x ^ 2 ∂Λ) :
    TauCeti.wassersteinEDist 1
      (P.map fun ω ↦
        ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) / Real.sqrt (∫ x, g x ^ 2 ∂Λ))
      (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∫ x, |g x| ^ 3 ∂Λ) / (Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3) := by
  set σ : ℝ := Real.sqrt (∫ x, g x ^ 2 ∂Λ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
  have hσ_sq : σ ^ 2 = ∫ x, g x ^ 2 ∂Λ := Real.sq_sqrt hpos.le
  let g₁ : X → ℝ := fun x ↦ g x / σ
  have hg₁_m : Measurable g₁ := hg.div_const σ
  have hg₁_int : Integrable g₁ Λ := hint.div_const σ
  have hg₁_var : ∫ x, g₁ x ^ 2 ∂Λ = 1 := by
    dsimp only [g₁]
    simp_rw [div_pow, div_eq_mul_inv]
    rw [integral_mul_const, hσ_sq, mul_inv_cancel₀ hpos.ne']
  have hg₁_cube_eq : (fun x ↦ |g₁ x| ^ 3) = fun x ↦ |g x| ^ 3 / σ ^ 3 := by
    ext x; dsimp only [g₁]; rw [abs_div, abs_of_pos hσ_pos, div_pow]
  have hg₁_int3 : Integrable (fun x ↦ |g₁ x| ^ 3) Λ := hg₁_cube_eq ▸ hint3.div_const (σ ^ 3)
  have hfun_eq : (fun ω ↦ ((∫ x, g x ∂N ω) - ∫ x, g x ∂Λ) / σ) =
      fun ω ↦ (∫ x, g₁ x ∂N ω) - ∫ x, g₁ x ∂Λ := by
    ext ω
    dsimp only [g₁]
    rw [integral_div, integral_div, sub_div]
  rw [hfun_eq]
  refine (hp.wassersteinEDist_linear_le hg₁_m hg₁_int hg₁_var hg₁_int3).trans_eq ?_
  rw [hg₁_cube_eq, integral_div]

/-- **Standardized `1`-Wasserstein normal approximation bound for Poisson shot-noise fields.**
Specializing `IsPoissonRandomMeasure.wassersteinEDist_standardized_linear_le` to the real shot-noise
slice `x ↦ K x y` bounds the `1`-Wasserstein distance between the standardized shot noise
`(shotNoise N K ω y - ∫ x, K x y ∂Λ) / √(∫ x, K x y ^ 2 ∂Λ)` and `gaussianReal 0 1`. -/
theorem IsPoissonRandomMeasure.wassersteinEDist_standardized_shotNoise_le [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {K : X → Y → ℝ} {y : Y}
    (hK : Measurable fun x ↦ K x y) (hint : Integrable (fun x ↦ K x y) Λ)
    (hint3 : Integrable (fun x ↦ |K x y| ^ 3) Λ) (hpos : 0 < ∫ x, K x y ^ 2 ∂Λ) :
    TauCeti.wassersteinEDist 1
      (P.map fun ω ↦
        (shotNoise N K ω y - ∫ x, K x y ∂Λ) / Real.sqrt (∫ x, K x y ^ 2 ∂Λ))
      (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∫ x, |K x y| ^ 3 ∂Λ) / (Real.sqrt (∫ x, K x y ^ 2 ∂Λ)) ^ 3) := by
  simpa only [shotNoise_def] using
    hp.wassersteinEDist_standardized_linear_le hK hint hint3 hpos

/-- **Growing-intensity `1`-Wasserstein bound for Poisson random measures of intensity `t • Λ`.**
If `N` has Poisson intensity `(t : ℝ≥0∞) • Λ` for `t : ℝ≥0` with `0 < t`, then the standardized
linear functional `((∫ x, g x ∂N ω) - (t : ℝ) * ∫ x, g x ∂Λ) / √((t : ℝ) * ∫ x, g x ^ 2 ∂Λ)` lies
within `1`-Wasserstein distance `(∫ |g|³ dΛ) / (σ³ * √t)` of `gaussianReal 0 1`. -/
theorem IsPoissonRandomMeasure.wassersteinEDist_smul_linear_le [SigmaFinite Λ]
    {t : ℝ≥0} (ht : 0 < t)
    (hp : IsPoissonRandomMeasure P N ((t : ℝ≥0∞) • Λ))
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    (hint3 : Integrable (fun x ↦ |g x| ^ 3) Λ) (hpos : 0 < ∫ x, g x ^ 2 ∂Λ) :
    TauCeti.wassersteinEDist 1
      (P.map fun ω ↦
        ((∫ x, g x ∂N ω) - (t : ℝ) * ∫ x, g x ∂Λ) /
          Real.sqrt ((t : ℝ) * ∫ x, g x ^ 2 ∂Λ))
      (gaussianReal 0 1) ≤
      ENNReal.ofReal
        ((∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt (t : ℝ))) := by
  have hsmul_eq : ((t : ℝ≥0∞) • Λ) = (t • Λ) := rfl
  let : SigmaFinite ((t : ℝ≥0∞) • Λ) := by rw [hsmul_eq]; infer_instance
  have ht_real : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hint_t : Integrable g ((t : ℝ≥0∞) • Λ) := hint.smul_measure ENNReal.coe_ne_top
  have hint3_t : Integrable (fun x ↦ |g x| ^ 3) ((t : ℝ≥0∞) • Λ) :=
    hint3.smul_measure ENNReal.coe_ne_top
  have hmean_t : ∫ x, g x ∂((t : ℝ≥0∞) • Λ) = (t : ℝ) * ∫ x, g x ∂Λ := by
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have hvar_t : ∫ x, g x ^ 2 ∂((t : ℝ≥0∞) • Λ) = (t : ℝ) * ∫ x, g x ^ 2 ∂Λ := by
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have hcube_t : ∫ x, |g x| ^ 3 ∂((t : ℝ≥0∞) • Λ) = (t : ℝ) * ∫ x, |g x| ^ 3 ∂Λ := by
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have hpos_t : 0 < ∫ x, g x ^ 2 ∂((t : ℝ≥0∞) • Λ) := by
    rw [hvar_t]; exact mul_pos ht_real hpos
  have hstep := hp.wassersteinEDist_standardized_linear_le hg hint_t hint3_t hpos_t
  rw [hmean_t, hvar_t, hcube_t] at hstep
  refine hstep.trans_eq ?_
  congr 1
  have hrt_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_real).ne'
  have hσ_ne : Real.sqrt (∫ x, g x ^ 2 ∂Λ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [Real.sqrt_mul ht_real.le, mul_pow]
  have hpow3 : (Real.sqrt (t : ℝ)) ^ 3 = (t : ℝ) * Real.sqrt (t : ℝ) := by
    calc (Real.sqrt (t : ℝ)) ^ 3 = (Real.sqrt (t : ℝ)) ^ 2 * Real.sqrt (t : ℝ) := by ring
      _ = (t : ℝ) * Real.sqrt (t : ℝ) := by rw [Real.sq_sqrt ht_real.le]
  rw [hpow3]
  field_simp [hrt_ne, hσ_ne, ht_real.ne']

end SteinBounds

/-! ### Quantitative Lyapunov Central Limit Theorems for Poisson Functionals -/

section LyapunovCLT

/-- **Quantitative Lyapunov `1`-Wasserstein central limit theorem for linear Poisson functionals.**
Along any filter `l : Filter ι` (in particular `atTop` on `ℕ`) of Poisson random measures
`(P i, N i, Λ i)` with kernels `g i ∈ L¹(Λ i) ∩ L³(Λ i)` of positive second moment satisfying
Lyapunov's third-moment condition `(∫ |g i|³ dΛ i) / (√(∫ (g i)² dΛ i))³ → 0`, the standardized
laws converge to `gaussianReal 0 1` in `1`-Wasserstein distance. -/
theorem tendsto_wassersteinEDist_poisson_linear_clt
    {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P : ∀ i, Measure (Ω i)} {N : ∀ i, Ω i → Measure (X i)}
    {Λ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (Λ i)]
    {g : ∀ i, X i → ℝ}
    (hp : ∀ᶠ i in l, IsPoissonRandomMeasure (P i) (N i) (Λ i))
    (hg : ∀ᶠ i in l, Measurable (g i))
    (hint : ∀ᶠ i in l, Integrable (g i) (Λ i))
    (hint3 : ∀ᶠ i in l, Integrable (fun x ↦ |g i x| ^ 3) (Λ i))
    (hpos : ∀ᶠ i in l, 0 < ∫ x, g i x ^ 2 ∂Λ i)
    (hlyap : Tendsto (fun i ↦
      (∫ x, |g i x| ^ 3 ∂Λ i) / (Real.sqrt (∫ x, g i x ^ 2 ∂Λ i)) ^ 3) l (𝓝 0)) :
    Tendsto (fun i ↦
      TauCeti.wassersteinEDist 1
        ((P i).map fun ω ↦
          ((∫ x, g i x ∂N i ω) - ∫ x, g i x ∂Λ i) / Real.sqrt (∫ x, g i x ^ 2 ∂Λ i))
        (gaussianReal 0 1)) l (𝓝 0) := by
  have hrhs : Tendsto (fun i ↦
      ENNReal.ofReal ((∫ x, |g i x| ^ 3 ∂Λ i) / (Real.sqrt (∫ x, g i x ^ 2 ∂Λ i)) ^ 3))
      l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlyap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hp, hg, hint, hint3, hpos] with i hpi hgi hi1 hi3 hposi
  exact hpi.wassersteinEDist_standardized_linear_le hgi hi1 hi3 hposi

/-- **Growing-intensity `1`-Wasserstein CLT (`t : ℝ≥0`, `t → ∞`).** For a fixed kernel
`g ∈ L¹(Λ) ∩ L³(Λ)` of positive second moment `∫ g² dΛ > 0` evaluated on Poisson random
measures `(P t, N t)` of intensity `(t : ℝ≥0∞) • Λ`, the standardized functionals converge to
`gaussianReal 0 1` in `1`-Wasserstein distance as `t → ∞`. -/
theorem tendsto_wassersteinEDist_poisson_smul_clt
    {Ω : ℝ≥0 → Type*} [∀ t, MeasurableSpace (Ω t)]
    {X : Type*} [MeasurableSpace X]
    {P : ∀ t : ℝ≥0, Measure (Ω t)} {N : ∀ t : ℝ≥0, Ω t → Measure X}
    {Λ : Measure X} [SigmaFinite Λ]
    (hp : ∀ᶠ t : ℝ≥0 in atTop, IsPoissonRandomMeasure (P t) (N t) ((t : ℝ≥0∞) • Λ))
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    (hint3 : Integrable (fun x ↦ |g x| ^ 3) Λ) (hpos : 0 < ∫ x, g x ^ 2 ∂Λ) :
    Tendsto (fun t : ℝ≥0 ↦
      TauCeti.wassersteinEDist 1
        ((P t).map fun ω ↦
          ((∫ x, g x ∂N t ω) - (t : ℝ) * ∫ x, g x ∂Λ) /
            Real.sqrt ((t : ℝ) * ∫ x, g x ^ 2 ∂Λ))
        (gaussianReal 0 1)) atTop (𝓝 0) := by
  let C : ℝ := (∫ x, |g x| ^ 3 ∂Λ) / (Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3
  have hcoe_top : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hsqrt_top : Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (t : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp hcoe_top
  have hlim_real : Tendsto (fun t : ℝ≥0 ↦
      (∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt (t : ℝ)))
      atTop (𝓝 0) := by
    have heq : (fun t : ℝ≥0 ↦
        (∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt (t : ℝ))) =
        fun t : ℝ≥0 ↦ C * (Real.sqrt (t : ℝ))⁻¹ := by
      ext t; dsimp only [C]; rw [div_mul_eq_div_div, div_eq_mul_inv]
    rw [heq]
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_top)
  have hrhs : Tendsto (fun t : ℝ≥0 ↦
      ENNReal.ofReal
        ((∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt (t : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0), hp] with t ht hpt
  exact hpt.wassersteinEDist_smul_linear_le ht hg hint hint3 hpos

/-- **Growing-intensity `1`-Wasserstein CLT (`t : ℝ`, `t → ∞`).** Real-parameter formulation of
`tendsto_wassersteinEDist_poisson_smul_clt` for Poisson random measures of intensity
`ENNReal.ofReal t • Λ` as `t → ∞` in `ℝ`. -/
theorem tendsto_wassersteinEDist_poisson_smul_real_clt
    {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    {X : Type*} [MeasurableSpace X]
    {P : ∀ t : ℝ, Measure (Ω t)} {N : ∀ t : ℝ, Ω t → Measure X}
    {Λ : Measure X} [SigmaFinite Λ]
    (hp : ∀ᶠ t : ℝ in atTop, IsPoissonRandomMeasure (P t) (N t) (ENNReal.ofReal t • Λ))
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ)
    (hint3 : Integrable (fun x ↦ |g x| ^ 3) Λ) (hpos : 0 < ∫ x, g x ^ 2 ∂Λ) :
    Tendsto (fun t : ℝ ↦
      TauCeti.wassersteinEDist 1
        ((P t).map fun ω ↦
          ((∫ x, g x ∂N t ω) - t * ∫ x, g x ∂Λ) /
            Real.sqrt (t * ∫ x, g x ^ 2 ∂Λ))
        (gaussianReal 0 1)) atTop (𝓝 0) := by
  let C : ℝ := (∫ x, |g x| ^ 3 ∂Λ) / (Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3
  have hlim_real : Tendsto (fun t : ℝ ↦
      (∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt t))
      atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦
        (∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt t)) =
        fun t : ℝ ↦ C * (Real.sqrt t)⁻¹ := by
      ext t; dsimp only [C]; rw [div_mul_eq_div_div, div_eq_mul_inv]
    rw [heq]
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  have hrhs : Tendsto (fun t : ℝ ↦
      ENNReal.ofReal
        ((∫ x, |g x| ^ 3 ∂Λ) / ((Real.sqrt (∫ x, g x ^ 2 ∂Λ)) ^ 3 * Real.sqrt t)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hp] with t ht hpt
  have ht_nn : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hof : ENNReal.ofReal t = (Real.toNNReal t : ℝ≥0∞) := rfl
  rw [hof] at hpt
  have hb := hpt.wassersteinEDist_smul_linear_le ht_nn hg hint hint3 hpos
  simpa only [Real.coe_toNNReal t ht.le] using hb

end LyapunovCLT

/-! ### Domain-Authentic Non-Vacuity Witness on `ℝ` -/

section Witness

/-- Non-vacuity and non-degeneracy witness on `ℝ`: for restricted Lebesgue intensity
`Λ = volume.restrict (Icc 0 1)`, canonical Poisson law `P = Λ.poissonLaw`, and indicator kernel
`g = (Icc 0 1).indicator 1`, the centered unit-variance Poisson count
`W ν = (∫ x, g x ∂ν) - ∫ x, g x ∂Λ` is genuinely non-Gaussian (`0 < W₁(P.map W, gaussianReal 0 1)`)
and satisfies Stein's upper bound `W₁(P.map W, gaussianReal 0 1) ≤ 1`. -/
theorem exists_poisson_stein_wasserstein_bound_real :
    ∃ (Λ : Measure ℝ) (P : Measure (Measure ℝ)) (g : ℝ → ℝ),
      SigmaFinite Λ ∧
      IsPoissonRandomMeasure P id Λ ∧
      Measurable g ∧
      Integrable g Λ ∧
      ∫ x, g x ^ 2 ∂Λ = 1 ∧
      Integrable (fun x ↦ |g x| ^ 3) Λ ∧
      0 < TauCeti.wassersteinEDist 1
        (P.map fun ν ↦ (∫ x, g x ∂ν) - ∫ x, g x ∂Λ) (gaussianReal 0 1) ∧
      TauCeti.wassersteinEDist 1
        (P.map fun ν ↦ (∫ x, g x ∂ν) - ∫ x, g x ∂Λ) (gaussianReal 0 1) ≤ 1 := by
  let A : Set ℝ := Icc (0 : ℝ) 1
  let Λ : Measure ℝ := (volume : Measure ℝ).restrict A
  have hA : MeasurableSet A := measurableSet_Icc
  have hΛA : Λ A = 1 := by
    dsimp only [Λ, A]
    rw [Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure Λ := ⟨by
    dsimp only [Λ, A]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp⟩
  let P : Measure (Measure ℝ) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let := hp.isProbabilityMeasure
  let g : ℝ → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hg_m : Measurable g := measurable_const.indicator hA
  have hg_int : Integrable g Λ :=
    Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      dsimp only [g]
      by_cases hx : x ∈ A <;> simp [hx])
  have hg_mean : ∫ x, g x ∂Λ = 1 := by
    dsimp only [g]
    rw [integral_indicator hA, setIntegral_const, Measure.real, hΛA]
    simp
  have hg_sq : (fun x ↦ g x ^ 2) = g := by
    ext x; dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hg_var : ∫ x, g x ^ 2 ∂Λ = 1 := by rw [hg_sq, hg_mean]
  have hg_cube : (fun x ↦ |g x| ^ 3) = g := by
    ext x; dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hg_int3 : Integrable (fun x ↦ |g x| ^ 3) Λ :=
    hg_int.congr (ae_of_all _ fun x ↦ (congrFun hg_cube x).symm)
  have hg_cube_val : ∫ x, |g x| ^ 3 ∂Λ = 1 := by rw [hg_cube, hg_mean]
  let W : Measure ℝ → ℝ := fun ν ↦ (∫ x, g x ∂ν) - ∫ x, g x ∂Λ
  have hW_ae : AEMeasurable W P := aemeasurable_centered_linear hp hg_m hg_int
  let : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hW_ae MeasurableSet.univ]; simp⟩
  have hle : TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ 1 := by
    have hb := hp.wassersteinEDist_linear_le hg_m hg_int hg_var hg_int3
    rw [hg_cube_val, ENNReal.ofReal_one] at hb
    exact hb
  have hpos : 0 < TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have heq_law : P.map W = gaussianReal 0 1 :=
      (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top
        (P.map W) (gaussianReal 0 1)).mp hzero
    have hmass_γ : (gaussianReal 0 1) {(-1 : ℝ)} = 0 := by
      let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton (-1 : ℝ)
    have hmass_W : (P.map W) {(-1 : ℝ)} ≠ 0 := by
      rw [Measure.map_apply_of_aemeasurable hW_ae (measurableSet_singleton (-1 : ℝ))]
      have hsub : {ν : Measure ℝ | id ν A = 0} ⊆ W ⁻¹' {(-1 : ℝ)} := by
        intro ν hν
        change (∫ x, g x ∂ν) - ∫ x, g x ∂Λ = -1
        have hint0 : ∫ x, g x ∂ν = 0 := by
          dsimp only [g]
          rw [integral_indicator hA, setIntegral_const, Measure.real]
          have hνA : ν A = 0 := hν
          simp [hνA]
        rw [hint0, hg_mean]; ring
      have hvoid : P {ν : Measure ℝ | id ν A = 0} = (ENNReal.expNeg 1 : ℝ≥0∞) := by
        rw [← Measure.voidProb_def, hp.voidProb_eq hA, hΛA]
      intro h0
      have hvoid0 : P {ν : Measure ℝ | id ν A = 0} = 0 := measure_mono_null hsub h0
      rw [hvoid] at hvoid0
      exact (by simp : (ENNReal.expNeg 1 : ℝ≥0∞) ≠ 0) hvoid0
    exact hmass_W (heq_law ▸ hmass_γ)
  exact ⟨Λ, P, g, inferInstance, hp, hg_m, hg_int, hg_var, hg_int3, hpos, hle⟩

end Witness

end TauCeti.Probability
