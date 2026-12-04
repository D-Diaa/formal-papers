module

public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import PaperLib.Probability.LargeDeviations.TransferPrinciples.ContractionExpEquiv
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Bryc's Inverse Varadhan Principle, Gibbs Exponential Tilting, Product LDPs, and Cramér Calculus

This module builds on `ContractionExpEquiv`, `Varadhan`, `Cramer`, and `MultivariateCramer` to
provide the variational, tilting, tensorization, and explicit Cramér-rate toolkit of large
deviation theory (Dembo–Zeitouni, Chapter 4 and Section 2.2):

- **Bryc's inverse Varadhan lemma**: an exponentially tight family of probability measures on a
  completely regular Hausdorff space whose logarithmic Laplace functionals converge on `X →ᵇ ℝ`
  satisfies a full LDP with good rate function `brycRate Λ`, which uniquely recovers `Λ` via
  Varadhan's dual formula (with both Lebesgue- and Bochner-integral interfaces and compact-space
  specialization).
- **Gibbs exponential tilting LDP**: for a family `{μ i}` satisfying a full LDP with rate `I` and
  a continuous potential `F : X → ℝ` satisfying Varadhan's tail condition (in particular any
  `F : X →ᵇ ℝ`), the tilted probability measures
  `gibbsTiltMeasure (ε i) (μ i) F = Z_i⁻¹ exp(F / ε i) dμ_i` satisfy a full LDP with the shifted
  rate function `tiltedRate I F x = (I x - F x + varadhanDual I F).toENNReal` (preserving
  goodness when `I` is good and `F` is bounded above).
- **Finite-product LDP tensorization**: independent product families `(μ i).prod (ν i)` on
  `X × Y` satisfy the weak LDP with sum rate `sumRate I J (x, y) = I x + J y` on regular spaces,
  upgrading to the full good-rate LDP under marginal exponential tightness (or compactness).
- **Cramér / Fenchel–Legendre rate-function calculus**: convexity, goodness under
  `0 ∈ interior (integrableExpSet X μ)`, unique-zero characterization `I(x) = 0 ↔ x = E[X]` (both
  univariate and multivariate), the exact **local quadratic expansion** around the mean
  `(cramerRate X μ x).toReal / (x - E[X])^2 → 1 / (2 * Var[X; μ])` when `0 < Var[X; μ]`, and
  explicit closed-form evaluations for Bernoulli (binary KL), Poisson, Exponential, and Gaussian
  laws.
- Concrete non-vacuity witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.LDPTransfer.bryc_inverse_varadhan_ldp`,
  `ProbabilityTheory.LDPTransfer.bryc_inverse_varadhan_compact`,
  `ProbabilityTheory.LDPTransfer.bryc_inverse_varadhan_integral`,
  `ProbabilityTheory.LDPTransfer.brycRate_unique_of_hasLDP`.
- `ProbabilityTheory.LDPTransfer.gibbsTiltMeasure`,
  `ProbabilityTheory.LDPTransfer.gibbsTiltMeasure_def`,
  `ProbabilityTheory.LDPTransfer.isProbabilityMeasure_gibbsTiltMeasure`,
  `ProbabilityTheory.LDPTransfer.tiltedRate`,
  `ProbabilityTheory.LDPTransfer.tiltedRate_def`,
  `ProbabilityTheory.LDPTransfer.lowerSemicontinuous_tiltedRate`,
  `ProbabilityTheory.LDPTransfer.isGoodRateFunction_tiltedRate`,
  `ProbabilityTheory.LDPTransfer.varadhan_upper_bound_isClosed`,
  `ProbabilityTheory.LDPTransfer.tiltedMeasure_ldp_rateShift`,
  `ProbabilityTheory.LDPTransfer.tiltedMeasure_ldp_rateShift_boundedContinuous`.
- `ProbabilityTheory.LDPTransfer.sumRate`,
  `ProbabilityTheory.LDPTransfer.sumRate_def`,
  `ProbabilityTheory.LDPTransfer.sumRate_apply`,
  `ProbabilityTheory.LDPTransfer.lowerSemicontinuous_sumRate`,
  `ProbabilityTheory.LDPTransfer.isGoodRateFunction_sumRate`,
  `ProbabilityTheory.LDPTransfer.product_weakLDP_sumRate`,
  `ProbabilityTheory.LDPTransfer.product_ldp_sumRate`,
  `ProbabilityTheory.LDPTransfer.product_ldp_sumRate_compact`.
- `ProbabilityTheory.LDPTransfer.cramerRate_convexOn`,
  `ProbabilityTheory.LDPTransfer.cramerRate_isGoodRateFunction`,
  `ProbabilityTheory.LDPTransfer.cramerRate_zero_iff_eq_mean`,
  `ProbabilityTheory.LDPTransfer.mvCramerRate_zero_iff_eq_mean`,
  `ProbabilityTheory.LDPTransfer.cramerRate_local_quadratic_cov`,
  `ProbabilityTheory.LDPTransfer.cramerRate_bernoulli_binaryKL`,
  `ProbabilityTheory.LDPTransfer.cramerRate_poisson_of_pos`,
  `ProbabilityTheory.LDPTransfer.cramerRate_poisson_zero`,
  `ProbabilityTheory.LDPTransfer.cramerRate_poisson_of_neg`,
  `ProbabilityTheory.LDPTransfer.cramerRate_poisson`,
  `ProbabilityTheory.LDPTransfer.cramerRate_exponential`,
  `ProbabilityTheory.LDPTransfer.cramerRate_gaussian_sq`.
- `ProbabilityTheory.LDPTransfer.tiltedMeasure_dirac_witness`,
  `ProbabilityTheory.LDPTransfer.product_ldp_gaussian_witness`,
  `ProbabilityTheory.LDPTransfer.cramerRate_local_quadratic_poisson_witness`,
  `ProbabilityTheory.LDPTransfer.bryc_inverse_varadhan_dirac_witness`.
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory.LDPTransfer

/-! ### Bryc's Inverse Varadhan Lemma -/

section BrycInverseVaradhan

variable {ι X : Type*}

/-- **Bryc's Inverse Varadhan Lemma (Dembo–Zeitouni Theorem 4.4.2).** If `X` is a completely
regular Hausdorff space with open sets measurable, `μ i` are probability measures, `ε → 0` and
`ε > 0` eventually along a nontrivial filter `l`, `μ` is exponentially tight, and the scaled
logarithmic Laplace functionals converge to `Λ f` for every `f : X →ᵇ ℝ`, then `μ` satisfies a
full LDP with good rate function `brycRate Λ`, and `Λ` equals `varadhanDual (brycRate Λ)` on
`X →ᵇ ℝ`. -/
theorem bryc_inverse_varadhan_ldp [TopologicalSpace X] [CompletelyRegularSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (ht : IsExponentiallyTight l ε μ)
    {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) :
    HasLDP l ε μ (brycRate Λ) ∧ IsGoodRateFunction (brycRate Λ) ∧
      ∀ f : X →ᵇ ℝ, (Λ f : EReal) = varadhanDual (brycRate Λ) f :=
  ⟨hasLDP_brycRate hε hε_pos ht hΛ, isGoodRateFunction_brycRate hε hε_pos ht hΛ,
    varadhanDual_brycRate_eq hε hε_pos ht hΛ⟩

/-- Compact-space specialization of Bryc's inverse Varadhan lemma (exponential tightness is
automatic on a compact Hausdorff space). -/
theorem bryc_inverse_varadhan_compact [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) :
    HasLDP l ε μ (brycRate Λ) ∧ IsGoodRateFunction (brycRate Λ) ∧
      ∀ f : X →ᵇ ℝ, (Λ f : EReal) = varadhanDual (brycRate Λ) f :=
  bryc_inverse_varadhan_ldp hε hε_pos (isExponentiallyTight_of_compactSpace hε_pos μ) hΛ

/-- Bochner-integral formulation of Bryc's inverse Varadhan lemma: convergence of
`ε i * log (∫ x, exp (f x / ε i) ∂μ i)` for every `f : X →ᵇ ℝ` under exponential tightness
implies the full good-rate LDP with rate `brycRate Λ`. -/
theorem bryc_inverse_varadhan_integral [TopologicalSpace X] [CompletelyRegularSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (ht : IsExponentiallyTight l ε μ)
    {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (∫ x, Real.exp (f x / (ε i : ℝ)) ∂μ i))) l
      (𝓝 (Λ f : EReal))) :
    HasLDP l ε μ (brycRate Λ) ∧ IsGoodRateFunction (brycRate Λ) ∧
      ∀ f : X →ᵇ ℝ, (Λ f : EReal) = varadhanDual (brycRate Λ) f := by
  have hΛ' : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal)) := fun f ↦ by
    refine (hΛ f).congr' (hε_pos.mono fun i _ ↦ ?_)
    have hint : Integrable (fun x ↦ Real.exp (f x / (ε i : ℝ))) (μ i) :=
      (integrable_const (Real.exp (‖f‖ / |(ε i : ℝ)|))).mono'
        (Real.continuous_exp.comp (f.continuous.div_const _)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
          exact (le_abs_self _).trans ((abs_div _ _).trans_le
            (div_le_div_of_nonneg_right (f.norm_coe_le_norm x) (abs_nonneg _))))
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  exact bryc_inverse_varadhan_ldp hε hε_pos ht hΛ'

/-- If an exponentially tight family already satisfies a full LDP with rate `I` on a completely
regular space, then `I` coincides with `brycRate Λ` where `Λ` is the limiting Laplace
functional on `X →ᵇ ℝ`. -/
theorem brycRate_unique_of_hasLDP [TopologicalSpace X] [CompletelyRegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (ht : IsExponentiallyTight l ε μ)
    {I : X → ℝ≥0∞} (hI : HasLDP l ε μ I) {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) :
    I = brycRate Λ :=
  rateFunction_unique_regular hI (hasLDP_brycRate hε hε_pos ht hΛ)

end BrycInverseVaradhan

/-! ### Gibbs Exponential Tilting Large Deviation Principle -/

section GibbsTilting

variable {ι X : Type*}

/-- **Gibbs exponentially tilted measure** at scale `e : ℝ≥0` with potential `F : X → ℝ`:
`dν / dμ = Z⁻¹ exp(F(x) / e)` where `Z = ∫⁻ x, exp(F(x) / e) ∂μ`. -/
noncomputable def gibbsTiltMeasure [MeasurableSpace X] (e : ℝ≥0) (μ : Measure X)
    (F : X → ℝ) : Measure X :=
  (∫⁻ x, ENNReal.ofReal (Real.exp (F x / (e : ℝ))) ∂μ)⁻¹ •
    μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (F x / (e : ℝ))))

/-- Definitional expansion of `gibbsTiltMeasure`. -/
theorem gibbsTiltMeasure_def [MeasurableSpace X] (e : ℝ≥0) (μ : Measure X) (F : X → ℝ) :
    gibbsTiltMeasure e μ F =
      (∫⁻ x, ENNReal.ofReal (Real.exp (F x / (e : ℝ))) ∂μ)⁻¹ •
        μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (F x / (e : ℝ)))) := by rfl

/-- When the partition function `Z = ∫⁻ x, exp(F(x) / e) ∂μ` is nonzero and finite,
`gibbsTiltMeasure e μ F` is a probability measure. -/
theorem isProbabilityMeasure_gibbsTiltMeasure [MeasurableSpace X] (e : ℝ≥0) (μ : Measure X)
    (F : X → ℝ)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (F x / (e : ℝ))) ∂μ ≠ 0)
    (hZtop : ∫⁻ x, ENNReal.ofReal (Real.exp (F x / (e : ℝ))) ∂μ ≠ ∞) :
    IsProbabilityMeasure (gibbsTiltMeasure e μ F) := by
  refine ⟨?_⟩
  rw [gibbsTiltMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ENNReal.inv_mul_cancel hZ0 hZtop]

/-- **Gibbs-tilted rate function** `(I(x) - F(x)) - inf_y (I(y) - F(y))` expressed equivalently
as `((I x : EReal) - (F x : EReal) + varadhanDual I F).toENNReal`. -/
noncomputable def tiltedRate (I : X → ℝ≥0∞) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  ((I x : EReal) - (F x : EReal) + varadhanDual I F).toENNReal

/-- Definitional expansion of `tiltedRate`. -/
theorem tiltedRate_def (I : X → ℝ≥0∞) (F : X → ℝ) (x : X) :
    tiltedRate I F x = ((I x : EReal) - (F x : EReal) + varadhanDual I F).toENNReal := by rfl

private lemma neg_iInf₂_ereal {α : Type*} (S : Set α) (f : α → EReal) :
    -(⨅ x ∈ S, f x) = ⨆ x ∈ S, -f x :=
  le_antisymm
    (EReal.neg_le.2 (le_iInf₂ fun x hx ↦ EReal.neg_le.1 (le_iSup₂_of_le x hx le_rfl)))
    (iSup₂_le fun x hx ↦ EReal.neg_le_neg_iff.2 (iInf₂_le x hx))

private lemma tiltedRate_ereal_eq {I : X → ℝ≥0∞} {F : X → ℝ} {c : ℝ}
    (hc : varadhanDual I F = (c : EReal)) (x : X) :
    (tiltedRate I F x : EReal) = (I x : EReal) - (F x : EReal) + (c : EReal) := by
  rw [tiltedRate_def, hc]
  rcases eq_or_ne (I x) ∞ with htop | hfin
  · simp [htop]
  · lift I x to ℝ≥0 using hfin with r hr
    have hle : (F x : EReal) - ((r : ℝ) : EReal) ≤ (c : EReal) := by
      rw [← hc, varadhanDual_eq_sSup_range, ← EReal.coe_nnreal_eq_coe_real]
      exact le_sSup ⟨x, by simp [← hr]⟩
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have heq : (((r : ℝ≥0∞) : EReal) - (F x : EReal) + (c : EReal)) =
        (((r : ℝ) - F x + c : ℝ) : EReal) := by
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add]
    rw [heq, EReal.coe_toENNReal (EReal.coe_nonneg.2 (by linarith))]

private lemma neg_iInf_tiltedRate_eq {I : X → ℝ≥0∞} {F : X → ℝ} {c : ℝ}
    (hc : varadhanDual I F = (c : EReal)) (S : Set X) :
    -((⨅ x ∈ S, tiltedRate I F x : ℝ≥0∞) : EReal) = varadhanDualOn S I F - (c : EReal) := by
  rw [EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, tiltedRate_ereal_eq hc]
  rw [varadhanDualOn_eq_sSup_image, sSup_image, neg_iInf₂_ereal]
  have hpoint : ∀ x : X, -((I x : EReal) - (F x : EReal) + (c : EReal)) =
      ((F x : EReal) - (I x : EReal)) - (c : EReal) := fun x ↦ by
    rcases eq_or_ne (I x) ∞ with htop | hfin
    · simp [htop]
    · lift I x to ℝ≥0 using hfin with r
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg,
        ← EReal.coe_sub, ← EReal.coe_sub]
      congr 1; ring
  simp_rw [hpoint]
  refine le_antisymm (iSup₂_le fun x hx ↦ EReal.sub_le_sub (le_iSup₂_of_le x hx le_rfl) le_rfl) ?_
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hle_zc : (⨆ x ∈ S, (F x : EReal) - (I x : EReal)) ≤ ((z + c : ℝ) : EReal) := by
    refine iSup₂_le fun x hx ↦ ?_
    have hx_lt : (F x : EReal) - (I x : EReal) - (c : EReal) < (z : EReal) :=
      lt_of_le_of_lt (le_iSup₂_of_le x hx le_rfl) hz
    rw [EReal.coe_add]
    have h1 := EReal.add_lt_add_of_lt_of_le hx_lt (le_refl (c : EReal))
      (EReal.coe_ne_bot c) (EReal.coe_ne_top c)
    rw [EReal.sub_add_cancel] at h1
    exact h1.le
  have hsub_le : (⨆ x ∈ S, (F x : EReal) - (I x : EReal)) - (c : EReal) ≤
      ((z + c : ℝ) : EReal) - (c : EReal) := EReal.sub_le_sub hle_zc le_rfl
  refine hsub_le.trans_eq ?_
  rw [← EReal.coe_sub]; congr 1; ring

/-- When `I` is lower semicontinuous, `F` is continuous, and `varadhanDual I F` is finite,
`tiltedRate I F` is lower semicontinuous. -/
theorem lowerSemicontinuous_tiltedRate [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) {F : X → ℝ} (hF : Continuous F)
    (hΛ_top : varadhanDual I F ≠ ⊤) (hΛ_bot : varadhanDual I F ≠ ⊥) :
    LowerSemicontinuous (tiltedRate I F) := by
  have hc : varadhanDual I F = ((varadhanDual I F).toReal : EReal) :=
    (EReal.coe_toReal hΛ_top hΛ_bot).symm
  set c : ℝ := (varadhanDual I F).toReal
  intro x a ha
  have ha' : (a : EReal) < (I x : EReal) - (F x : EReal) + (c : EReal) := by
    rw [← tiltedRate_ereal_eq hc x]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 ha
  rcases eq_or_ne a ∞ with rfl | ha_fin
  · exact absurd ha not_top_lt
  lift a to ℝ≥0 using ha_fin with r
  have ha_real : (((r : ℝ) + F x - c : ℝ) : EReal) < (I x : EReal) := by
    rcases eq_or_ne (I x) ∞ with htop | hfin
    · rw [htop]; exact EReal.coe_lt_top _
    · lift I x to ℝ≥0 using hfin with s
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha'
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real ha_real
  have hδ : 0 < b - ((r : ℝ) + F x - c) := by
    rw [EReal.coe_lt_coe_iff] at hb1; linarith
  have hF_nhds : ∀ᶠ y in 𝓝 x, F y < F x + (b - ((r : ℝ) + F x - c)) :=
    hF.continuousAt.eventually (gt_mem_nhds (by linarith))
  rcases lt_or_ge b 0 with hbneg | hbnn
  · filter_upwards [hF_nhds] with y hyF
    change (r : ℝ≥0∞) < tiltedRate I F y
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, tiltedRate_ereal_eq hc y]
    rcases eq_or_ne (I y) ∞ with htop | hfin
    · simp [htop]
    · lift I y to ℝ≥0 using hfin with s
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [s.coe_nonneg]
  · have hlt : ENNReal.ofReal b < I x := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hbnn]
      exact hb2
    filter_upwards [hI x (ENNReal.ofReal b) hlt, hF_nhds] with y hyI hyF
    change (r : ℝ≥0∞) < tiltedRate I F y
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, tiltedRate_ereal_eq hc y]
    rcases eq_or_ne (I y) ∞ with htop | hfin
    · simp [htop]
    · lift I y to ℝ≥0 using hfin with s
      have hb_lt_s : b < (s : ℝ) := (ENNReal.ofReal_lt_coe_iff hbnn).1 hyI
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith

/-- **Goodness of `tiltedRate I F`.** If `I` is a good rate function, `F` is continuous and
bounded above, and `varadhanDual I F` is finite, then `tiltedRate I F` is a good rate function. -/
theorem isGoodRateFunction_tiltedRate [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddAbove (Set.range F)) (hΛ_top : varadhanDual I F ≠ ⊤)
    (hΛ_bot : varadhanDual I F ≠ ⊥) :
    IsGoodRateFunction (tiltedRate I F) := by
  have hlsc := lowerSemicontinuous_tiltedRate hI.lowerSemicontinuous hF hΛ_top hΛ_bot
  have hc : varadhanDual I F = ((varadhanDual I F).toReal : EReal) :=
    (EReal.coe_toReal hΛ_top hΛ_bot).symm
  set c : ℝ := (varadhanDual I F).toReal
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  let β : ℝ≥0∞ := (α : ℝ≥0∞) + ENNReal.ofReal (M - c)
  have hβ_ne_top : β ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
  refine (hI.isCompact_sublevel β hβ_ne_top).of_isClosed_subset
    (hlsc.isClosed_preimage (α : ℝ≥0∞)) fun x hx ↦ ?_
  have hx' : (I x : EReal) - (F x : EReal) + (c : EReal) ≤ ((α : ℝ) : EReal) := by
    rw [← tiltedRate_ereal_eq hc x, ← EReal.coe_nnreal_eq_coe_real]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hx
  rcases eq_or_ne (I x) ∞ with htop | hfin
  · simp [htop] at hx'
  · change I x ≤ β
    lift I x to ℝ≥0 using hfin with s
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx'
    have hFx : F x ≤ M := hM (mem_range_self x)
    have hle : (s : ℝ) ≤ (α : ℝ) + max (M - c) 0 := by linarith [le_max_left (M - c) 0]
    dsimp only [β]
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add,
      EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, EReal.coe_ennreal_ofReal,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle

private lemma exists_slab_partition' {L M δ : ℝ} (hLM : L < M) (hδ : 0 < δ) :
    ∃ (m : ℕ) (y : ℕ → ℝ), 0 < m ∧ (∀ k < m, y (k + 1) - y k ≤ δ) ∧
      Set.Icc L M ⊆ ⋃ k ∈ Finset.range m, Set.Icc (y k) (y (k + 1)) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((M - L) / δ)
  set m : ℕ := k₀ + 1
  have hm_real : (0 : ℝ) < m := by positivity
  set step : ℝ := (M - L) / m
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hLM) hm_real
  set y : ℕ → ℝ := fun k ↦ L + (k : ℝ) * step
  refine ⟨m, y, Nat.succ_pos _, fun k _ ↦ ?_, fun u ⟨huL, huM⟩ ↦ ?_⟩
  · rw [show y (k + 1) - y k = step by dsimp [y]; push_cast; ring]
    refine (div_le_iff₀ hm_real).2 ?_
    linarith [(div_lt_iff₀ hδ).1 (lt_trans hk₀ (by dsimp [m]; push_cast; linarith : _ < (m : ℝ)))]
  · by_cases hu_eq : u = M
    · refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self k₀)) ?_
      have hyM : y m = M := by dsimp [y, step]; rw [mul_div_cancel₀ _ hm_real.ne']; ring
      have hyk₀ : y k₀ ≤ M := by
        rw [← hyM]; dsimp [y]; nlinarith [show (k₀ : ℝ) ≤ m by dsimp [m]; push_cast; linarith]
      exact ⟨hu_eq ▸ hyk₀, hu_eq ▸ hyM.ge⟩
    · set k : ℕ := ⌊(u - L) / step⌋₊
      have hk_lt : k < m := (Nat.floor_lt (div_nonneg (sub_nonneg.2 huL) hstep_pos.le)).2 <| by
        dsimp [step]; rw [div_div_eq_mul_div, div_lt_iff₀ (sub_pos.2 hLM), mul_comm (m : ℝ)]
        exact mul_lt_mul_of_pos_right (sub_lt_sub_right (lt_of_le_of_ne huM hu_eq) L) hm_real
      refine Set.mem_biUnion (Finset.mem_range.2 hk_lt) ⟨?_, ?_⟩
      · dsimp [y]; linarith [(le_div_iff₀ hstep_pos).1
          (Nat.floor_le (div_nonneg (sub_nonneg.2 huL) hstep_pos.le))]
      · have hlt_succ : (u - L) / step < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [y]; push_cast; linarith [(div_lt_iff₀ hstep_pos).1 hlt_succ]

private lemma mul_log_ofReal_exp_div_mul' {e : ℝ≥0} (he : 0 < e) (c : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (e : ℝ))) * x) =
      (c : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  have he_real : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 he_real.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ _ he_real.ne']

private lemma limsup_coe_add' {l : Filter ι} [l.NeBot] (c : ℝ) (u : ι → EReal) :
    limsup (fun i ↦ (c : EReal) + u i) l = (c : EReal) + limsup u l := by
  have hc : Tendsto (fun _ : ι ↦ (c : EReal)) l (𝓝 (c : EReal)) := tendsto_const_nhds
  refine le_antisymm ?_ ?_
  · exact (EReal.limsup_add_le (.inl (by rw [hc.limsup_eq]; exact EReal.coe_ne_bot c))
      (.inl (by rw [hc.limsup_eq]; exact EReal.coe_ne_top c))).trans_eq (by rw [hc.limsup_eq])
  · calc (c : EReal) + limsup u l
      _ = limsup u l + liminf (fun _ : ι ↦ (c : EReal)) l := by rw [hc.liminf_eq, add_comm]
      _ ≤ limsup (u + fun _ : ι ↦ (c : EReal)) l := EReal.le_limsup_add
      _ = limsup (fun i ↦ (c : EReal) + u i) l := by
          congr 1; ext i; exact add_comm (u i) (c : EReal)

private lemma limsup_setLIntegral_le_add' [MeasurableSpace X] {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i) (μ : ι → Measure X) {S : Set X}
    (hS : MeasurableSet S) {φ : X → ℝ} (c : ℝ) (hφ : ∀ x ∈ S, φ x ≤ c) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      (c : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l := by
  refine (limsup_le_limsup (hε_pos.mono fun i hi ↦ ?_)).trans_eq (limsup_coe_add' c _)
  have hint : ∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      ENNReal.ofReal (Real.exp (c / (ε i : ℝ))) * μ i S :=
    (setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hφ x hx) (NNReal.coe_nonneg _)))).trans_eq
      (by simp)
  rw [← mul_log_ofReal_exp_div_mul' hi c (μ i S)]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hint) (by exact_mod_cast (ε i).2)

/-- **Closed-set Varadhan variational upper bound.** Under `HasLDP l ε μ I` with probability
measures `μ i`, continuous `φ : X → ℝ`, and `HasVaradhanTailCondition l ε μ φ`, every closed set
`C ⊆ X` satisfies `limsup (ε i * log ∫⁻_{x ∈ C} exp(φ x / ε i) ∂μ i) ≤ varadhanDualOn C I φ`. -/
theorem varadhan_upper_bound_isClosed [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {φ : X → ℝ} (hφ : Continuous φ)
    (htail : HasVaradhanTailCondition l ε μ φ) {C : Set X} (hC : IsClosed C) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in C, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn C I φ := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨B, hΛB, hBz⟩ := EReal.exists_between_coe_real hz
  set δ : ℝ := z - B
  have hδ : 0 < δ := sub_pos.2 (EReal.coe_lt_coe_iff.1 hBz)
  set L : ℝ := B - 1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((EReal.tendsto_nhds_bot_iff_real.1 ((hasVaradhanTailCondition_def l ε μ φ).1 htail)) B)
  set M : ℝ := max M₀ (L + 1)
  have hLM : L < M := lt_of_lt_of_le (lt_add_one L) (le_max_right M₀ (L + 1))
  obtain ⟨m, y, hm_pos, hy_mesh, hy_cover⟩ := exists_slab_partition' hLM hδ
  set F : ℕ → Set X := fun k ↦ C ∩ {x : X | y k ≤ φ x ∧ φ x ≤ y (k + 1)}
  have hF_closed : ∀ k, IsClosed (F k) := fun k ↦
    hC.inter ((isClosed_le continuous_const hφ).inter (isClosed_le hφ continuous_const))
  have hA0_le : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in C ∩ {x | φ x < L},
        ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤ (z : EReal) := by
    have hle_zero : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (μ i (C ∩ {x | φ x < L}))) l ≤ 0 := by
      refine (limsup_le_limsup (Eventually.of_forall fun i ↦
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
          (ENNReal.log_le_zero_iff.2 prob_le_one))).trans_eq (limsup_const 0)
    refine (limsup_setLIntegral_le_add' hε_pos μ
      (hC.measurableSet.inter (isOpen_lt hφ continuous_const).measurableSet) L
      (fun _ hx ↦ le_of_lt hx.2)).trans ((add_le_add_right hle_zero (L : EReal)).trans ?_)
    rw [add_zero, EReal.coe_le_coe_iff]; dsimp [L]; linarith [EReal.coe_lt_coe_iff.1 hBz]
  have hFk_le : ∀ k ∈ Finset.range m, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      (z : EReal) := fun k hk ↦ by
    have hmesh_k := hy_mesh k (Finset.mem_range.1 hk)
    refine (limsup_setLIntegral_le_add' hε_pos μ (hF_closed k).measurableSet (y (k + 1))
      (fun _ hx ↦ hx.2.2)).trans
      ((add_le_add_right (h.upper_bound (F k) (hF_closed k)) _).trans ?_)
    rcases eq_or_ne (⨅ x ∈ F k, I x) ∞ with htop | hfin
    · simp [htop]
    · lift (⨅ x ∈ F k, I x) to ℝ≥0 using hfin with r hr
      have h_inf_bound : y (k + 1) - (r : ℝ) ≤ z := by
        by_contra hgt; push Not at hgt
        set η : ℝ := (y (k + 1) - (r : ℝ) - z) / 2
        let r_plus : ℝ≥0 := ⟨(r : ℝ) + η, add_nonneg r.2 (by dsimp [η]; linarith)⟩
        have hex : ∃ x₂ ∈ F k, I x₂ < (r_plus : ℝ≥0∞) := by
          simpa only [iInf_lt_iff, exists_prop] using (show (⨅ x ∈ F k, I x) < (r_plus : ℝ≥0∞) by
            rw [← hr, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
            change (r : ℝ) < (r : ℝ) + η; dsimp [η]; linarith)
        obtain ⟨x₂, hx₂F, hx₂_lt⟩ := hex
        obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ≥0, I x₂ = r₂ :=
          ⟨(I x₂).toNNReal, (ENNReal.coe_toNNReal (ne_top_of_lt hx₂_lt)).symm⟩
        rw [hr₂, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hx₂_lt
        have hr_plus_val : (r_plus : ℝ) = (r : ℝ) + η := rfl
        have h1 : (φ x₂ : EReal) - (I x₂ : EReal) < (B : EReal) :=
          lt_of_le_of_lt (by rw [varadhanDualOn_eq_sSup_image]; exact le_sSup ⟨x₂, hx₂F.1, rfl⟩) hΛB
        rw [hr₂, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at h1
        have hyk_le : y k ≤ φ x₂ := hx₂F.2.1
        dsimp [δ, η] at *; linarith
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have htail_C : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in C ∩ {x | M ≤ φ x},
        ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤ (z : EReal) := by
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (lintegral_mono_set Set.inter_subset_right))
      (EReal.coe_nonneg.2 (ε i).2))).trans ((hM₀ M (le_max_left _ _)).le.trans hBz.le)
  have hcover_C : C =
      (C ∩ {x | φ x < L}) ∪ ((⋃ k ∈ Finset.range m, F k) ∪ (C ∩ {x | M ≤ φ x})) := by
    ext x; constructor
    · intro hxC
      rcases lt_or_ge (φ x) L with h1 | h1
      · exact Or.inl ⟨hxC, h1⟩
      · exact Or.inr ((le_or_gt M (φ x)).symm.imp
          (fun h2 ↦ by
            obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hy_cover ⟨h1, h2.le⟩)
            exact mem_biUnion hk ⟨hxC, hxk⟩)
          (fun h2 ↦ ⟨hxC, h2⟩))
    · rintro (⟨hxC, _⟩ | (hxF | ⟨hxC, _⟩))
      · exact hxC
      · obtain ⟨_, _, hx⟩ := mem_iUnion₂.1 hxF; exact hx.1
      · exact hxC
  have hint_split : ∀ i, ∫⁻ x in C, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      (∫⁻ x in C ∩ {x | φ x < L}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        ((∑ k ∈ Finset.range m,
          ∫⁻ x in F k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        (∫⁻ x in C ∩ {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) := fun i ↦ by
    conv_lhs => rw [hcover_C]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ((lintegral_union_le _ _ _).trans
      (add_le_add_left (TauCeti.lintegral_biUnion_finset_le (Finset.range m) F _) _)) _)
  refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (hint_split i)) (by exact_mod_cast (ε i).2))).trans_eq ?_).trans
    (max_le hA0_le (max_le (Finset.sup_le hFk_le) htail_C))
  rw [limsup_mul_log_add hε, limsup_mul_log_add hε,
    limsup_mul_log_finset_sum_of_nonempty hε (Finset.nonempty_range_iff.2 hm_pos.ne')]

/-- **Gibbs Exponential-Tilting LDP (Dembo–Zeitouni Theorem 4.3.1).** Let `μ i` be probability
measures satisfying `HasLDP l ε μ I` with `ε → 0` and `ε > 0` eventually along nontrivial `l`,
and let `F : X → ℝ` be continuous with `HasVaradhanTailCondition l ε μ F` and
`varadhanDual I F ≠ ⊤`. Then the Gibbs tilted measures `gibbsTiltMeasure (ε i) (μ i) F` are
eventually probability measures and satisfy the full LDP with shifted rate function
`tiltedRate I F`. -/
theorem tiltedMeasure_ldp_rateShift [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {F : X → ℝ} (hF : Continuous F)
    (htail : HasVaradhanTailCondition l ε μ F) (hΛ_top : varadhanDual I F ≠ ⊤) :
    (∀ᶠ i in l, IsProbabilityMeasure (gibbsTiltMeasure (ε i) (μ i) F)) ∧
      HasLDP l ε (fun i ↦ gibbsTiltMeasure (ε i) (μ i) F) (tiltedRate I F) := by
  have hΛ_bot : varadhanDual I F ≠ ⊥ := by
    have hinf0 : sInf (Set.range I) = 0 := h.sInf_range_eq_zero
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := sInf_lt_iff.1 (by simp [hinf0] : sInf (Set.range I) < 1)
    have hfin : I x₀ ≠ ∞ := ne_top_of_lt (hx₀.trans ENNReal.one_lt_top)
    lift I x₀ to ℝ≥0 using hfin with r hr
    intro hbot
    have hle : (F x₀ : EReal) - ((r : ℝ) : EReal) ≤ ⊥ := by
      rw [← hbot, varadhanDual_eq_sSup_range, ← EReal.coe_nnreal_eq_coe_real]
      exact le_sSup ⟨x₀, by simp [← hr]⟩
    rw [← EReal.coe_sub] at hle
    exact not_lt_of_ge hle (EReal.bot_lt_coe _)
  set c : ℝ := (varadhanDual I F).toReal
  have hc : varadhanDual I F = (c : EReal) := (EReal.coe_toReal hΛ_top hΛ_bot).symm
  let Z : ι → ℝ≥0∞ := fun i ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (F x / (ε i : ℝ))) ∂μ i
  have hZ_lim : Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (Z i)) l (𝓝 (c : EReal)) :=
    hc ▸ h.tendsto_varadhan_prob hε hε_pos hF htail
  have hZ_pos : ∀ i, Z i ≠ 0 := fun i h0 ↦ by
    have hae : (fun x ↦ ENNReal.ofReal (Real.exp (F x / (ε i : ℝ)))) =ᵐ[μ i] 0 :=
      (lintegral_eq_zero_iff (by fun_prop)).1 h0
    have hempty : ∀ᵐ x ∂μ i, False := hae.mono fun x hx0 ↦
      (ENNReal.ofReal_pos.2 (Real.exp_pos (F x / (ε i : ℝ)))).ne' hx0
    have : (ae (μ i)).NeBot := ae_neBot.2 (NeZero.ne (μ i))
    exact Filter.NeBot.ne ‹_› (Filter.empty_mem_iff_bot.1 hempty)
  have hZ_ne_top : ∀ᶠ i in l, Z i ≠ ∞ := by
    have hlt : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (Z i) < ((c + 1 : ℝ) : EReal) :=
      (tendsto_order.1 hZ_lim).2 _ (EReal.coe_lt_coe_iff.2 (lt_add_one c))
    filter_upwards [hε_pos, hlt] with i hi hlt_i htop
    rw [htop, ENNReal.log_top,
      EReal.mul_top_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))] at hlt_i
    exact not_top_lt hlt_i
  have hprob : ∀ᶠ i in l, IsProbabilityMeasure (gibbsTiltMeasure (ε i) (μ i) F) :=
    hZ_ne_top.mono fun i htop ↦ isProbabilityMeasure_gibbsTiltMeasure (ε i) (μ i) F (hZ_pos i) htop
  have hlog_eq : ∀ {S : Set X}, MeasurableSet S →
      (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (gibbsTiltMeasure (ε i) (μ i) F S)) =ᶠ[l]
        fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log
          (∫⁻ x in S, ENNReal.ofReal (Real.exp (F x / (ε i : ℝ))) ∂μ i) +
            (-(((ε i : ℝ) : EReal) * ENNReal.log (Z i))) := fun {S} hS ↦ by
    filter_upwards [hε_pos, hZ_ne_top] with i _ _
    rw [gibbsTiltMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hS,
      ENNReal.log_mul_add, ENNReal.log_inv,
      EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)) (EReal.coe_ne_top _),
      mul_neg, add_comm]
  have hnegZ_lim : Tendsto (fun i ↦ -(((ε i : ℝ) : EReal) * ENNReal.log (Z i))) l
      (𝓝 ((-c : ℝ) : EReal)) := by
    rw [EReal.coe_neg]; exact continuous_neg.continuousAt.tendsto.comp hZ_lim
  refine ⟨hprob, lowerSemicontinuous_tiltedRate h.lowerSemicontinuous hF hΛ_top hΛ_bot,
    fun G hG ↦ ?_, fun C hC ↦ ?_⟩
  · rw [neg_iInf_tiltedRate_eq hc G, liminf_congr (hlog_eq hG.measurableSet)]
    have hlow := h.varadhan_lower_bound_open hε_pos hG hF.lowerSemicontinuous
    have hadd_liminf : liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log
        (∫⁻ x in G, ENNReal.ofReal (Real.exp (F x / (ε i : ℝ))) ∂μ i)) l + ((-c : ℝ) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log
          (∫⁻ x in G, ENNReal.ofReal (Real.exp (F x / (ε i : ℝ))) ∂μ i) +
            (-(((ε i : ℝ) : EReal) * ENNReal.log (Z i)))) l := by
      rw [← hnegZ_lim.liminf_eq]
      exact EReal.le_liminf_add
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact (add_le_add_left hlow _).trans hadd_liminf
  · rw [neg_iInf_tiltedRate_eq hc C, limsup_congr (hlog_eq hC.measurableSet)]
    have hup := varadhan_upper_bound_isClosed hε hε_pos h hF htail hC
    have hadd_limsup : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log
        (∫⁻ x in C, ENNReal.ofReal (Real.exp (F x / (ε i : ℝ))) ∂μ i) +
          (-(((ε i : ℝ) : EReal) * ENNReal.log (Z i)))) l ≤
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log
          (∫⁻ x in C, ENNReal.ofReal (Real.exp (F x / (ε i : ℝ))) ∂μ i)) l +
            ((-c : ℝ) : EReal) := by
      rw [← hnegZ_lim.limsup_eq]
      exact EReal.limsup_add_le (.inr (by rw [hnegZ_lim.limsup_eq]; exact EReal.coe_ne_top _))
        (.inr (by rw [hnegZ_lim.limsup_eq]; exact EReal.coe_ne_bot _))
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact hadd_limsup.trans (add_le_add_left hup _)

/-- **Bounded-continuous Gibbs exponential-tilting LDP.** For any `F : X →ᵇ ℝ`, Varadhan's tail
condition and finiteness of `varadhanDual I F` hold automatically, and when `I` is good,
`tiltedRate I F` is also a good rate function. -/
theorem tiltedMeasure_ldp_rateShift_boundedContinuous [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) (F : X →ᵇ ℝ) :
    (∀ᶠ i in l, IsProbabilityMeasure (gibbsTiltMeasure (ε i) (μ i) F)) ∧
      HasLDP l ε (fun i ↦ gibbsTiltMeasure (ε i) (μ i) F) (tiltedRate I F) ∧
      IsGoodRateFunction (tiltedRate I F) := by
  have hbdd : BddAbove (Set.range (F : X → ℝ)) :=
    ⟨‖F‖, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (F.norm_coe_le_norm x)).2⟩
  have hΛ_top : varadhanDual I F ≠ ⊤ := by
    have hle : varadhanDual I F ≤ (‖F‖ : EReal) := by
      rw [varadhanDual_eq_sSup_range]
      refine sSup_le fun _ ⟨x, hx⟩ ↦ hx ▸ ?_
      have h1 : (F x : EReal) ≤ (‖F‖ : EReal) :=
        EReal.coe_le_coe_iff.2 (abs_le.1 (F.norm_coe_le_norm x)).2
      exact (EReal.sub_le_sub h1 (EReal.coe_ennreal_nonneg (I x))).trans (by simp)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hΛ_bot : varadhanDual I F ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := h.exists_eq_zero hI
    intro hbot
    have hle : (F x₀ : EReal) ≤ ⊥ := by
      have hsup := le_sSup (s := Set.range fun x : X ↦ (F x : EReal) - (I x : EReal)) ⟨x₀, rfl⟩
      dsimp only at hsup
      rw [← varadhanDual_eq_sSup_range, hbot, hx₀, EReal.coe_ennreal_zero, sub_zero] at hsup
      exact hsup
    exact not_lt_of_ge hle (EReal.bot_lt_coe _)
  have hres := tiltedMeasure_ldp_rateShift hε hε_pos h F.continuous
    (hasVaradhanTailCondition_boundedContinuous hε_pos μ F) hΛ_top
  exact ⟨hres.1, hres.2, isGoodRateFunction_tiltedRate hI F.continuous hbdd hΛ_top hΛ_bot⟩

end GibbsTilting

/-! ### Finite-Product LDP Tensorization -/

section ProductLDP

variable {ι X Y : Type*}

/-- Sum rate function `(x, y) ↦ I x + J y` on the product space `X × Y`. -/
def sumRate (I : X → ℝ≥0∞) (J : Y → ℝ≥0∞) (p : X × Y) : ℝ≥0∞ :=
  I p.1 + J p.2

/-- Definitional expansion of `sumRate`. -/
theorem sumRate_def (I : X → ℝ≥0∞) (J : Y → ℝ≥0∞) :
    sumRate I J = fun p ↦ I p.1 + J p.2 := by rfl

/-- Pointwise evaluation of `sumRate`. -/
@[simp, grind =]
theorem sumRate_apply (I : X → ℝ≥0∞) (J : Y → ℝ≥0∞) (x : X) (y : Y) :
    sumRate I J (x, y) = I x + J y := by rfl

private lemma exists_split_of_lt_add {α : ℝ≥0} {a b : ℝ≥0∞} (h : (α : ℝ≥0∞) < a + b) :
    ∃ u v : ℝ≥0, α ≤ u + v ∧ (u = 0 ∨ (u : ℝ≥0∞) < a) ∧ (v = 0 ∨ (v : ℝ≥0∞) < b) := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at h; exact ⟨0, α, by simp, Or.inl rfl, Or.inr h⟩
  by_cases hb0 : b = 0
  · rw [hb0, add_zero] at h; exact ⟨α, 0, by simp, Or.inr h, Or.inl rfl⟩
  by_cases ha_top : a = ∞
  · exact ⟨α, 0, by simp, Or.inr (ha_top ▸ ENNReal.coe_lt_top), Or.inl rfl⟩
  by_cases hb_top : b = ∞
  · exact ⟨0, α, by simp, Or.inl rfl, Or.inr (hb_top ▸ ENNReal.coe_lt_top)⟩
  lift a to ℝ≥0 using ha_top with s
  lift b to ℝ≥0 using hb_top with t
  have hst : (α : ℝ) < (s : ℝ) + (t : ℝ) := by
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add] at h
    exact h
  have hs_pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast ha0))
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hb0))
  set η : ℝ := ((s : ℝ) + (t : ℝ) - (α : ℝ)) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  let u : ℝ≥0 := ⟨max 0 ((s : ℝ) - η), le_max_left _ _⟩
  let v : ℝ≥0 := ⟨max 0 ((t : ℝ) - η), le_max_left _ _⟩
  refine ⟨u, v, ?_, Or.inr ?_, Or.inr ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_add]
    have h1 : (s : ℝ) - η ≤ u := le_max_right _ _
    have h2 : (t : ℝ) - η ≤ v := le_max_right _ _
    dsimp [η] at *; linarith
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; exact max_lt hs_pos (by linarith)
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; exact max_lt ht_pos (by linarith)

private lemma limsup_mul_log_prob_ne_top [MeasurableSpace X] {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (S : Set X) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top 0)
    ((limsup_le_limsup (Eventually.of_forall fun i ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
        (ENNReal.log_le_zero_iff.2 prob_le_one))).trans_eq (limsup_const 0))

/-- `sumRate I J` is lower semicontinuous whenever `I` and `J` are lower semicontinuous. -/
theorem lowerSemicontinuous_sumRate [TopologicalSpace X] [TopologicalSpace Y]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞} (hI : LowerSemicontinuous I) (hJ : LowerSemicontinuous J) :
    LowerSemicontinuous (sumRate I J) := by
  intro ⟨x, y⟩ a ha
  have ha' : a < I x + J y := ha
  have ha_ne_top : a ≠ ∞ := ne_top_of_lt ha'
  lift a to ℝ≥0 using ha_ne_top with r
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [ENNReal.coe_zero] at ha'
    have hpos_or : 0 < I x ∨ 0 < J y := by
      by_contra h0; push Not at h0
      exact ha'.ne' (by simp [nonpos_iff_eq_zero.1 h0.1, nonpos_iff_eq_zero.1 h0.2])
    rcases hpos_or with hIx | hJy
    · rw [nhds_prod_eq]
      exact ((hI x 0 hIx).prod_mk (Eventually.of_forall fun _ : Y ↦ trivial)).mono
        fun _ ⟨h1, _⟩ ↦ lt_of_lt_of_le h1 le_self_add
    · rw [nhds_prod_eq]
      exact ((Eventually.of_forall fun _ : X ↦ trivial).prod_mk
        (hJ y 0 hJy)).mono fun _ ⟨_, h2⟩ ↦ lt_of_lt_of_le h2 le_add_self
  · obtain ⟨u, v, huv, hu, hv⟩ := exists_split_of_lt_add ha'
    have hU : ∀ᶠ x' in 𝓝 x, (u : ℝ≥0∞) ≤ I x' ∧ (u = 0 ∨ (u : ℝ≥0∞) < I x') := by
      rcases hu with rfl | hu_lt
      · exact Eventually.of_forall fun _ ↦ ⟨zero_le, Or.inl rfl⟩
      · exact (hI x u hu_lt).mono fun _ h ↦ ⟨le_of_lt h, Or.inr h⟩
    have hV : ∀ᶠ y' in 𝓝 y, (v : ℝ≥0∞) ≤ J y' ∧ (v = 0 ∨ (v : ℝ≥0∞) < J y') := by
      rcases hv with rfl | hv_lt
      · exact Eventually.of_forall fun _ ↦ ⟨zero_le, Or.inl rfl⟩
      · exact (hJ y v hv_lt).mono fun _ h ↦ ⟨le_of_lt h, Or.inr h⟩
    have hnb : ∀ᶠ p : X × Y in 𝓝 (x, y),
        ((u : ℝ≥0∞) ≤ I p.1 ∧ (u = 0 ∨ (u : ℝ≥0∞) < I p.1)) ∧
        ((v : ℝ≥0∞) ≤ J p.2 ∧ (v = 0 ∨ (v : ℝ≥0∞) < J p.2)) := by
      rw [nhds_prod_eq]; exact hU.prod_mk hV
    filter_upwards [hnb] with p ⟨⟨hp1_le, hp1_lt⟩, ⟨hp2_le, hp2_lt⟩⟩
    change (r : ℝ≥0∞) < I p.1 + J p.2
    have huv' : (r : ℝ≥0∞) ≤ (u : ℝ≥0∞) + (v : ℝ≥0∞) := by exact_mod_cast huv
    rcases hp1_lt with rfl | h1
    · rcases hp2_lt with rfl | h2
      · rw [zero_add] at huv; exact absurd (le_zero_iff.1 huv) hr0
      · exact lt_of_le_of_lt huv' (by simpa using lt_of_lt_of_le h2 le_add_self)
    · exact lt_of_le_of_lt huv' (ENNReal.add_lt_add_of_lt_of_le ENNReal.coe_ne_top h1 hp2_le)

/-- `sumRate I J` is a good rate function on `X × Y` whenever `I` and `J` are good rate
functions. -/
theorem isGoodRateFunction_sumRate [TopologicalSpace X] [TopologicalSpace Y]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞} (hI : IsGoodRateFunction I) (hJ : IsGoodRateFunction J) :
    IsGoodRateFunction (sumRate I J) := by
  have hlsc := lowerSemicontinuous_sumRate hI.lowerSemicontinuous hJ.lowerSemicontinuous
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  refine ((hI.isCompact_sublevel α hα).prod (hJ.isCompact_sublevel α hα)).of_isClosed_subset
    (hlsc.isClosed_preimage α) fun p hp ↦ ?_
  have hp' : I p.1 + J p.2 ≤ α := hp
  exact ⟨le_trans le_self_add hp', le_trans le_add_self hp'⟩

/-- **Product Weak-LDP Tensorization.** If `μ i` and `ν i` are probability measures satisfying
weak LDPs with rates `I` and `J` on regular spaces `X` and `Y`, then `(μ i).prod (ν i)` satisfies
the weak LDP on `X × Y` with rate `sumRate I J`. -/
theorem product_weakLDP_sumRate [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞}
    (hμ : HasWeakLDP l ε μ I) (hν : HasWeakLDP l ε ν J) :
    HasWeakLDP l ε (fun i ↦ (μ i).prod (ν i)) (sumRate I J) := by
  refine ⟨lowerSemicontinuous_sumRate hμ.lowerSemicontinuous hν.lowerSemicontinuous,
    fun G hG ↦ ?_, fun K hK ↦ ?_⟩
  · rw [sInf_image, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf]
    rw [neg_iInf₂_ereal]
    refine iSup₂_le fun ⟨x, y⟩ hxy ↦ ?_
    obtain ⟨U, V, hU, hV, hxU, hyV, hUVG⟩ := isOpen_prod_iff.1 hG x y hxy
    have hlow_U := hμ.lower_bound U hU
    have hlow_V := hν.lower_bound V hV
    rw [sInf_image] at hlow_U hlow_V
    have hIx : -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ x' ∈ U, I x' : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le x hxU))
    have hJy : -((J y : ℝ≥0∞) : EReal) ≤ -((⨅ y' ∈ V, J y' : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le y hyV))
    have hsum_neg : -((sumRate I J (x, y) : ℝ≥0∞) : EReal) =
        -((I x : ℝ≥0∞) : EReal) + -((J y : ℝ≥0∞) : EReal) := by
      rw [sumRate_apply, EReal.coe_ennreal_add, EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot _))
        (Or.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg]
    calc -((sumRate I J (x, y) : ℝ≥0∞) : EReal)
        _ = -((I x : ℝ≥0∞) : EReal) + -((J y : ℝ≥0∞) : EReal) := hsum_neg
        _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l +
              liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i V)) l :=
            add_le_add (hIx.trans hlow_U) (hJy.trans hlow_V)
        _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) +
              ((ε i : ℝ) : EReal) * ENNReal.log (ν i V)) l := EReal.le_liminf_add
        _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) G)) l := by
            refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
            have hmul : ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) +
                ((ε i : ℝ) : EReal) * ENNReal.log (ν i V) =
                ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) (U ×ˢ V)) := by
              rw [Measure.prod_prod, ENNReal.log_mul_add,
                EReal.left_distrib_of_nonneg_of_ne_top
                  (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)) (EReal.coe_ne_top _)]
            rw [hmul]
            exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hUVG))
              (EReal.coe_nonneg.2 (ε i).2)
  · rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simpa only [measure_empty, Set.image_empty, sInf_empty] using hμ.upper_bound ∅ isCompact_empty
    · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rw [sInf_image] at hz
      rcases le_or_gt 0 z with hz_nn | hz_neg
      · refine (limsup_le_limsup (Eventually.of_forall fun i ↦
          mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
            (ENNReal.log_le_zero_iff.2 prob_le_one))).trans ?_
        rw [limsup_const]
        exact EReal.coe_nonneg.2 hz_nn
      · set α : ℝ≥0 := ⟨-z, neg_nonneg.2 hz_neg.le⟩
        have hα_lt : (α : ℝ≥0∞) < ⨅ p ∈ K, sumRate I J p := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_nnreal_eq_coe_real]
          have hz_eq : ((α : ℝ) : EReal) = -(z : EReal) := by rw [← EReal.coe_neg]; rfl
          rw [hz_eq]
          exact EReal.neg_lt_of_neg_lt hz
        set K₁ : Set X := Prod.fst '' K
        set K₂ : Set Y := Prod.snd '' K
        have hK₁ : IsCompact K₁ := hK.image continuous_fst
        have hK₂ : IsCompact K₂ := hK.image continuous_snd
        have hpt : ∀ p ∈ K, ∃ (A : Set X) (B : Set Y),
            IsClosed A ∧ A ∈ 𝓝 p.1 ∧ IsClosed B ∧ B ∈ 𝓝 p.2 ∧
            ∃ (u v : ℝ≥0), (α : ℝ≥0) ≤ u + v ∧
              (∀ x' ∈ A, (u : ℝ≥0∞) ≤ I x') ∧ (∀ y' ∈ B, (v : ℝ≥0∞) ≤ J y') := by
          intro ⟨x, y⟩ hxy
          have hxy_lt : (α : ℝ≥0∞) < I x + J y := lt_of_lt_of_le hα_lt (iInf₂_le (x, y) hxy)
          obtain ⟨u, v, huv, hu, hv⟩ := exists_split_of_lt_add hxy_lt
          obtain ⟨A, hA_mem, hA_cl, hA_sub⟩ :
              ∃ A ∈ 𝓝 x, IsClosed A ∧ ∀ x' ∈ A, (u : ℝ≥0∞) ≤ I x' := by
            rcases hu with rfl | hu_lt
            · exact ⟨Set.univ, Filter.univ_mem, isClosed_univ, fun _ _ ↦ zero_le⟩
            · obtain ⟨A, ⟨hA_mem, hA_cl⟩, hA_sub⟩ :=
                (closed_nhds_basis x).mem_iff.1 (hμ.lowerSemicontinuous x u hu_lt)
              exact ⟨A, hA_mem, hA_cl, fun x' hx' ↦ le_of_lt (hA_sub hx')⟩
          obtain ⟨B, hB_mem, hB_cl, hB_sub⟩ :
              ∃ B ∈ 𝓝 y, IsClosed B ∧ ∀ y' ∈ B, (v : ℝ≥0∞) ≤ J y' := by
            rcases hv with rfl | hv_lt
            · exact ⟨Set.univ, Filter.univ_mem, isClosed_univ, fun _ _ ↦ zero_le⟩
            · obtain ⟨B, ⟨hB_mem, hB_cl⟩, hB_sub⟩ :=
                (closed_nhds_basis y).mem_iff.1 (hν.lowerSemicontinuous y v hv_lt)
              exact ⟨B, hB_mem, hB_cl, fun y' hy' ↦ le_of_lt (hB_sub hy')⟩
          exact ⟨A, B, hA_cl, hA_mem, hB_cl, hB_mem, u, v, huv, hA_sub, hB_sub⟩
        choose A B hA_cl hA_mem hB_cl hB_mem u v huv hA_sub hB_sub using hpt
        have hopen_cover : K ⊆ ⋃ (p : K), interior (A p.1 p.2) ×ˢ interior (B p.1 p.2) := by
          intro p hp
          refine Set.mem_iUnion.2 ⟨⟨p, hp⟩, ?_, ?_⟩
          · exact mem_interior_iff_mem_nhds.2 (hA_mem p hp)
          · exact mem_interior_iff_mem_nhds.2 (hB_mem p hp)
        obtain ⟨t, ht⟩ := hK.elim_finite_subcover
          (fun p : K ↦ interior (A p.1 p.2) ×ˢ interior (B p.1 p.2))
          (fun p ↦ isOpen_interior.prod isOpen_interior) hopen_cover
        have ht_ne : t.Nonempty := by
          rcases t.eq_empty_or_nonempty with rfl | hne
          · obtain ⟨p, hp⟩ := hK_ne
            have := ht hp; simp at this
          · exact hne
        let R : K → Set (X × Y) := fun p ↦ (A p.1 p.2 ∩ K₁) ×ˢ (B p.1 p.2 ∩ K₂)
        have hK_sub : K ⊆ ⋃ p ∈ t, R p := by
          intro p hp
          obtain ⟨q, hqt, hqp⟩ := Set.mem_iUnion₂.1 (ht hp)
          refine Set.mem_biUnion hqt ⟨⟨interior_subset hqp.1, ⟨p, hp, rfl⟩⟩,
            ⟨interior_subset hqp.2, ⟨p, hp, rfl⟩⟩⟩
        have hR_bound : ∀ p ∈ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
            ENNReal.log (((μ i).prod (ν i)) (R p))) l ≤ (z : EReal) := fun p _ ↦ by
          have hup_A := hμ.upper_bound (A p.1 p.2 ∩ K₁) (hK₁.inter_left (hA_cl p.1 p.2))
          have hup_B := hν.upper_bound (B p.1 p.2 ∩ K₂) (hK₂.inter_left (hB_cl p.1 p.2))
          rw [sInf_image] at hup_A hup_B
          have hu_le : -((⨅ x' ∈ A p.1 p.2 ∩ K₁, I x' : ℝ≥0∞) : EReal) ≤
              -((u p.1 p.2 : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (le_iInf₂ fun x' hx' ↦ hA_sub p.1 p.2 x' hx'.1))
          have hv_le : -((⨅ y' ∈ B p.1 p.2 ∩ K₂, J y' : ℝ≥0∞) : EReal) ≤
              -((v p.1 p.2 : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (le_iInf₂ fun y' hy' ↦ hB_sub p.1 p.2 y' hy'.1))
          have hprod_eq : ∀ i, ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) (R p)) =
              ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A p.1 p.2 ∩ K₁)) +
              ((ε i : ℝ) : EReal) * ENNReal.log (ν i (B p.1 p.2 ∩ K₂)) := fun i ↦ by
            dsimp [R]
            rw [Measure.prod_prod, ENNReal.log_mul_add,
              EReal.left_distrib_of_nonneg_of_ne_top
                (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)) (EReal.coe_ne_top _)]
          simp_rw [hprod_eq]
          calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A p.1 p.2 ∩ K₁)) +
                ((ε i : ℝ) : EReal) * ENNReal.log (ν i (B p.1 p.2 ∩ K₂))) l
              _ ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A p.1 p.2 ∩ K₁))) l +
                    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i (B p.1 p.2 ∩ K₂))) l :=
                  EReal.limsup_add_le (Or.inr (limsup_mul_log_prob_ne_top _))
                    (Or.inl (limsup_mul_log_prob_ne_top _))
              _ ≤ -((u p.1 p.2 : ℝ≥0∞) : EReal) + -((v p.1 p.2 : ℝ≥0∞) : EReal) :=
                  add_le_add (hup_A.trans hu_le) (hup_B.trans hv_le)
              _ ≤ (z : EReal) := by
                  rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
                    ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
                  have huv' : (α : ℝ) ≤ (u p.1 p.2 : ℝ) + (v p.1 p.2 : ℝ) := by
                    exact_mod_cast huv p.1 p.2
                  change -(u p.1 p.2 : ℝ) + -(v p.1 p.2 : ℝ) ≤ z
                  have : (α : ℝ) = -z := rfl
                  linarith
        calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) K)) l
            _ ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
                  ENNReal.log (((μ i).prod (ν i)) (⋃ p ∈ t, R p))) l :=
                limsup_le_limsup (Eventually.of_forall fun i ↦
                  mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hK_sub))
                    (EReal.coe_nonneg.2 (ε i).2))
            _ = t.sup fun p ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
                  ENNReal.log (((μ i).prod (ν i)) (R p))) l :=
                limsup_mul_log_measure_biUnion_finset_of_nonempty hε _ ht_ne R
            _ ≤ (z : EReal) := Finset.sup_le hR_bound

/-- **Full Product-LDP Tensorization.** If `μ i` and `ν i` are exponentially tight probability
measures satisfying full LDPs with rates `I` and `J` on regular Hausdorff spaces `X` and `Y`, then
`(μ i).prod (ν i)` satisfies the full LDP on `X × Y` with good rate function `sumRate I J`. -/
theorem product_ldp_sumRate [TopologicalSpace X] [RegularSpace X] [T2Space X] [MeasurableSpace X]
    [TopologicalSpace Y] [RegularSpace Y] [T2Space Y] [MeasurableSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞}
    (hμ : HasLDP l ε μ I) (hν : HasLDP l ε ν J)
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν) :
    HasLDP l ε (fun i ↦ (μ i).prod (ν i)) (sumRate I J) ∧ IsGoodRateFunction (sumRate I J) := by
  have hw := product_weakLDP_sumRate hε hμ.hasWeakLDP hν.hasWeakLDP
  have ht := isExponentiallyTight_prod hε htμ htν
  exact ⟨hw.hasLDP_of_isExponentiallyTight hε ht,
    hw.isGoodRateFunction_of_isExponentiallyTight ht⟩

/-- Compact-space specialization of product-LDP tensorization (exponential tightness is automatic
on compact Hausdorff factors). -/
theorem product_ldp_sumRate_compact [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞}
    (hμ : HasLDP l ε μ I) (hν : HasLDP l ε ν J) :
    HasLDP l ε (fun i ↦ (μ i).prod (ν i)) (sumRate I J) ∧ IsGoodRateFunction (sumRate I J) :=
  product_ldp_sumRate hε hμ hν
    (isExponentiallyTight_of_compactSpace hε_pos μ)
    (isExponentiallyTight_of_compactSpace hε_pos ν)

end ProductLDP

/-! ### Cramér / Fenchel–Legendre Rate-Function Calculus & Local Quadratic Expansion -/

section CramerCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The univariate Cramér rate function `cramerRate X μ` is convex on `ℝ`. -/
theorem cramerRate_convexOn (X : Ω → ℝ) (μ : Measure Ω) :
    ConvexOn ℝ≥0 Set.univ (cramerRate X μ) :=
  convexOn_cramerRate X μ

/-- When `0 ∈ interior (integrableExpSet X μ)`, `cramerRate X μ` is a good rate function. -/
theorem cramerRate_isGoodRateFunction {μ : Measure Ω} {X : Ω → ℝ}
    (h0 : 0 ∈ interior (integrableExpSet X μ)) :
    IsGoodRateFunction (cramerRate X μ) :=
  isGoodRateFunction_cramerRate h0

/-- **Unique-zero characterization (univariate Cramér).** When `0 ∈ interior (integrableExpSet X μ)`
under a probability measure `μ`, `cramerRate X μ x = 0 ↔ x = μ[X]`. -/
theorem cramerRate_zero_iff_eq_mean {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h0 : 0 ∈ interior (integrableExpSet X μ)) (x : ℝ) :
    cramerRate X μ x = 0 ↔ x = μ[X] :=
  cramerRate_eq_zero_iff h0

/-- **Unique-zero characterization (multivariate Cramér).** When
`0 ∈ interior (mvIntegrableExpSet μ)` for a probability measure `μ` on
`EuclideanSpace ℝ (Fin d)`, `mvCramerRate μ x = 0 ↔ x = ∫ y, y ∂μ`. -/
theorem mvCramerRate_zero_iff_eq_mean {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (h0 : 0 ∈ interior (mvIntegrableExpSet μ))
    (x : EuclideanSpace ℝ (Fin d)) :
    mvCramerRate μ x = 0 ↔ x = ∫ y, y ∂μ :=
  mvCramerRate_eq_zero_iff h0

private lemma cramerRate_eq_of_deriv_cgf {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {t : ℝ} (ht : t ∈ interior (integrableExpSet X μ)) :
    cramerRate X μ (deriv (cgf X μ) t) =
      ENNReal.ofReal (t * deriv (cgf X μ) t - cgf X μ t) := by
  have ht_mem : t ∈ integrableExpSet X μ := interior_subset ht
  set x : ℝ := deriv (cgf X μ) t
  refine le_antisymm ?_ (by rw [cramerRate_def]; exact le_sSup ⟨t, ht_mem, rfl⟩)
  rw [cramerRate_def]
  refine sSup_le ?_
  rintro _ ⟨s, hs_mem, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hs_int : Integrable (fun ω ↦ Real.exp (s * X ω)) μ := hs_mem
  have ht_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := ht_mem
  set ν : Measure Ω := μ.tilted (t * X ·)
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tilted (μ := μ) (f := fun ω ↦ t * X ω) ht_int
  have hX_int_ν : Integrable X ν := (memLp_tilted_mul ht 1).integrable le_rfl
  have hmean_ν : ν[X] = x := integral_tilted_mul_self ht
  have hexp_int_ν : Integrable (fun ω ↦ Real.exp ((s - t) * X ω)) ν := by
    rw [integrable_tilted_iff ht_int]
    have hmul_eq : (fun ω ↦ Real.exp (t * X ω) • Real.exp ((s - t) * X ω)) =
        fun ω ↦ Real.exp (s * X ω) := by
      ext ω; rw [smul_eq_mul, ← Real.exp_add]; congr 1; ring
    exact hmul_eq ▸ hs_int
  have hjensen : (s - t) * ν[X] ≤ cgf X ν (s - t) :=
    mul_integral_le_cgf hX_int_ν hexp_int_ν
  have hcgf_ν : cgf X ν (s - t) = cgf X μ s - cgf X μ t := by
    rw [cgf, cgf, cgf]
    have hmgf_t_pos : 0 < mgf X μ t := mgf_pos ht_int
    have hmgf_s_pos : 0 < mgf X μ s := mgf_pos hs_int
    have hmgf_eq : mgf X ν (s - t) = mgf X μ s / mgf X μ t := by
      rw [mgf, mgf, mgf, integral_tilted]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]
      have hring : ∀ ω, t * X ω + (s - t) * X ω = s * X ω := fun ω ↦ by ring
      simp_rw [hring, integral_div]
    rw [hmgf_eq, Real.log_div hmgf_s_pos.ne' hmgf_t_pos.ne']
  rw [hmean_ν, hcgf_ν] at hjensen
  linarith

/-- **Local quadratic expansion of Cramér's rate function around the mean.**
If `0 ∈ interior (integrableExpSet X μ)` and `0 < Var[X; μ]` under a probability measure `μ`, then
`(cramerRate X μ x).toReal / (x - μ[X])^2 → 1 / (2 * Var[X; μ])` as `x → μ[X]`, `x ≠ μ[X]`. -/
theorem cramerRate_local_quadratic_cov {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h0 : 0 ∈ interior (integrableExpSet X μ)) (hvar : 0 < Var[X; μ]) :
    Tendsto (fun x : ℝ ↦ (cramerRate X μ x).toReal / (x - μ[X]) ^ 2)
      (𝓝[≠] μ[X]) (𝓝 (1 / (2 * Var[X; μ]))) := by
  set Λ : ℝ → ℝ := cgf X μ
  set m : ℝ := μ[X]
  set v : ℝ := Var[X; μ]
  have hΛ0 : Λ 0 = 0 := cgf_zero
  have hderiv0 : deriv Λ 0 = m := by
    dsimp [Λ, m]; rw [deriv_cgf_zero h0, probReal_univ, div_one]
  have hvar0 : iteratedDeriv 2 Λ 0 = v := by
    have h1 := variance_tilted_mul h0
    have hzero_fun : (fun ω ↦ (0 : ℝ) * X ω) = 0 := by ext ω; simp
    rw [hzero_fun, MeasureTheory.tilted_zero] at h1
    exact h1.symm
  have hΛ_an : AnalyticOnNhd ℝ Λ (interior (integrableExpSet X μ)) := analyticOnNhd_cgf
  have hdΛ_an : AnalyticOnNhd ℝ (deriv Λ) (interior (integrableExpSet X μ)) :=
    fun t ht ↦ (hΛ_an t ht).deriv
  have hd2Λ_an : AnalyticOnNhd ℝ (iteratedDeriv 2 Λ) (interior (integrableExpSet X μ)) :=
    fun t ht ↦ by
      have : iteratedDeriv 2 Λ = deriv (deriv Λ) := by
        ext u; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]; exact (hdΛ_an t ht).deriv
  have hd2_cont0 : ContinuousAt (iteratedDeriv 2 Λ) 0 := (hd2Λ_an 0 h0).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  obtain ⟨δ₂, hδ₂_pos, hδ₂_pos2⟩ :=
    Metric.eventually_nhds_iff.1 (hd2_cont0.eventually (lt_mem_nhds (hvar0.symm ▸ hvar)))
  set δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have hIcc_sub : Set.Icc (-δ) δ ⊆ interior (integrableExpSet X μ) := fun t ht ↦
    hδ₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hδ1 : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hIcc_pos : ∀ t ∈ Set.Icc (-δ) δ, 0 < iteratedDeriv 2 Λ t := fun t ht ↦
    hδ₂_pos2 (by
      rw [Real.dist_eq, sub_zero]
      have hδ2 : δ < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
      rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hdΛ_hasDeriv : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt (deriv Λ) (iteratedDeriv 2 Λ t) t :=
    fun t ht ↦ by
      have hdiff : DifferentiableAt ℝ (deriv Λ) t := (hdΛ_an t (hIcc_sub ht)).differentiableAt
      have heq : deriv (deriv Λ) t = iteratedDeriv 2 Λ t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact heq ▸ hdiff.hasDerivAt
  have hdΛ_cont : ContinuousOn (deriv Λ) (Set.Icc (-δ) δ) :=
    fun t ht ↦ (hdΛ_an t (hIcc_sub ht)).continuousAt.continuousWithinAt
  have hdΛ_strictMono : StrictMonoOn (deriv Λ) (Set.Icc (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-δ) δ) hdΛ_cont fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (-δ) δ := interior_subset ht
      rw [(hdΛ_hasDeriv t ht_icc).deriv]
      exact hIcc_pos t ht_icc
  -- Step 1: `(t * deriv Λ t - Λ t) / (deriv Λ t - m)^2 → 1 / (2 * v)` as `t → 0, t ≠ 0`
  let g : ℝ → ℝ := fun t ↦ t * deriv Λ t - Λ t
  have hg0 : g 0 = 0 := by simp [g, hΛ0]
  have hg_hasDeriv : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt g (t * iteratedDeriv 2 Λ t) t :=
    fun t ht ↦ by
      have h1 : HasDerivAt (fun s ↦ s * deriv Λ s)
          (1 * deriv Λ t + t * iteratedDeriv 2 Λ t) t :=
        (hasDerivAt_id t).mul (hdΛ_hasDeriv t ht)
      have h2 : HasDerivAt Λ (deriv Λ t) t := (hΛ_an t (hIcc_sub ht)).differentiableAt.hasDerivAt
      convert h1.sub h2 using 1; ring
  have hnum_lim : Tendsto (fun t : ℝ ↦ g t / t ^ 2) (𝓝[≠] 0) (𝓝 (v / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhds_nhds.1 (hd2_cont0.div_const 2) ε hε
    refine ⟨min δ ρ, lt_min hδ_pos hρ_pos, fun t ht_ne ht_dist ↦ ?_⟩
    have ht_abs : |t| < min δ ρ := by simpa [Real.dist_eq] using ht_dist
    have ht_lt_δ : |t| < δ := lt_of_lt_of_le ht_abs (min_le_left _ _)
    have ht_lt_ρ : |t| < ρ := lt_of_lt_of_le ht_abs (min_le_right _ _)
    have hgt_eq : ∃ u, |u| < |t| ∧ g t / t ^ 2 = iteratedDeriv 2 Λ u / 2 := by
      have hsq_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have hsub : Set.Icc t 0 ⊆ Set.Icc (-δ) δ := fun u hu ↦
          ⟨by linarith [hu.1, (abs_lt.1 ht_lt_δ).1], by linarith [hu.2, hδ_pos]⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g
          (fun u ↦ u * iteratedDeriv 2 Λ u) ht_neg
          (fun u hu ↦ (hg_hasDeriv u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hg_hasDeriv u (hsub (Set.Ioo_subset_Icc_self hu)))
          (fun s ↦ s ^ 2) (fun u ↦ 2 * u) (continuous_pow 2).continuousOn
          (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
        refine ⟨u, by rw [abs_of_neg hu_mem.2, abs_of_neg ht_neg]; linarith [hu_mem.1], ?_⟩
        rw [hg0] at hu_eq
        have hcancel : g t * 2 = t ^ 2 * iteratedDeriv 2 Λ u :=
          mul_right_cancel₀ hu_mem.2.ne (by linarith [hu_eq])
        rw [div_eq_div_iff hsq_ne two_ne_zero]; exact hcancel.trans (mul_comm _ _)
      · have hsub : Set.Icc 0 t ⊆ Set.Icc (-δ) δ := fun u hu ↦
          ⟨by linarith [hu.1, hδ_pos], by linarith [hu.2, (abs_lt.1 ht_lt_δ).2]⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g
          (fun u ↦ u * iteratedDeriv 2 Λ u) ht_pos
          (fun u hu ↦ (hg_hasDeriv u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hg_hasDeriv u (hsub (Set.Ioo_subset_Icc_self hu)))
          (fun s ↦ s ^ 2) (fun u ↦ 2 * u) (continuous_pow 2).continuousOn
          (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
        refine ⟨u, by rw [abs_of_pos hu_mem.1, abs_of_pos ht_pos]; exact hu_mem.2, ?_⟩
        rw [hg0] at hu_eq
        have hcancel : g t * 2 = t ^ 2 * iteratedDeriv 2 Λ u :=
          mul_right_cancel₀ hu_mem.1.ne' (by linarith [hu_eq])
        rw [div_eq_div_iff hsq_ne two_ne_zero]; exact hcancel.trans (mul_comm _ _)
    obtain ⟨u, hu_lt, hgu⟩ := hgt_eq
    rw [hgu, ← hvar0]
    exact hρ (by rw [Real.dist_eq, sub_zero]; exact lt_trans hu_lt ht_lt_ρ)
  have hden_lim : Tendsto (fun t : ℝ ↦ ((deriv Λ t - m) / t) ^ 2) (𝓝[≠] 0) (𝓝 (v ^ 2)) := by
    have hslope : Tendsto (fun t : ℝ ↦ (deriv Λ t - m) / t) (𝓝[≠] 0) (𝓝 v) := by
      have h1 := (hdΛ_hasDeriv 0 ⟨by linarith, by linarith⟩).tendsto_slope_zero
      simpa [hderiv0, hvar0, smul_eq_mul, div_eq_inv_mul] using h1
    exact hslope.pow 2
  have hquot_t : Tendsto (fun t : ℝ ↦ g t / (deriv Λ t - m) ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / (2 * v))) := by
    have h1 : Tendsto (fun t : ℝ ↦ (g t / t ^ 2) / ((deriv Λ t - m) / t) ^ 2) (𝓝[≠] 0)
        (𝓝 ((v / 2) / v ^ 2)) :=
      hnum_lim.div hden_lim (pow_ne_zero 2 hvar.ne')
    have hv_eq : (v / 2) / v ^ 2 = 1 / (2 * v) := by field_simp [hvar.ne']
    rw [hv_eq] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 ht)]
  -- Step 2: Pull back from `t → 0` to `x → m` using the strict-monotone bijection `deriv Λ`
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.1 hquot_t ε hε
  set ρ : ℝ := min δ η
  have hρ_pos : 0 < ρ := lt_min hδ_pos hη_pos
  have hρ_le_δ : ρ ≤ δ := min_le_left _ _
  have hlo : deriv Λ (-ρ) < m := by
    rw [← hderiv0]
    exact hdΛ_strictMono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhi : m < deriv Λ ρ := by
    rw [← hderiv0]
    exact hdΛ_strictMono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hρ_pos
  set r : ℝ := min (m - deriv Λ (-ρ)) (deriv Λ ρ - m)
  have hr_pos : 0 < r := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)
  refine ⟨r, hr_pos, fun x hx_ne hx_dist ↦ ?_⟩
  have hx_abs : |x - m| < r := by simpa [Real.dist_eq] using hx_dist
  have hx_mem : x ∈ Set.Icc (deriv Λ (-ρ)) (deriv Λ ρ) := by
    have h1 := (abs_lt.1 hx_abs).1
    have h2 := (abs_lt.1 hx_abs).2
    have hr1 : r ≤ m - deriv Λ (-ρ) := min_le_left _ _
    have hr2 : r ≤ deriv Λ ρ - m := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hsub_ρ : Set.Icc (-ρ) ρ ⊆ Set.Icc (-δ) δ :=
    Set.Icc_subset_Icc (by linarith) hρ_le_δ
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ)
    (hdΛ_cont.mono hsub_ρ) hx_mem
  have ht_ne : t ≠ 0 := by
    intro ht0; apply hx_ne; rw [← ht_eq, ht0, hderiv0]; rfl
  have ht_lt_ρ : |t| < ρ := by
    rw [abs_lt]
    have hx_gt : deriv Λ (-ρ) < deriv Λ t := by
      rw [ht_eq]; linarith [(abs_lt.1 hx_abs).1, min_le_left (m - deriv Λ (-ρ)) (deriv Λ ρ - m)]
    have hx_lt : deriv Λ t < deriv Λ ρ := by
      rw [ht_eq]; linarith [(abs_lt.1 hx_abs).2, min_le_right (m - deriv Λ (-ρ)) (deriv Λ ρ - m)]
    constructor
    · by_contra hle; push Not at hle
      have hteq : t = -ρ := le_antisymm hle ht_mem.1
      rw [hteq] at hx_gt; exact lt_irrefl _ hx_gt
    · by_contra hge; push Not at hge
      have hteq : t = ρ := le_antisymm ht_mem.2 hge
      rw [hteq] at hx_lt; exact lt_irrefl _ hx_lt
  have hrate_eq : (cramerRate X μ x).toReal = g t := by
    rw [← ht_eq, cramerRate_eq_of_deriv_cgf (hIcc_sub (hsub_ρ ht_mem))]
    have hg_pos : 0 < g t := by
      have h1 := cramerRate_pos_of_ne_integral h0 (x := deriv Λ t) (by rwa [ht_eq])
      rw [cramerRate_eq_of_deriv_cgf (hIcc_sub (hsub_ρ ht_mem)), ENNReal.ofReal_pos] at h1
      exact h1
    exact ENNReal.toReal_ofReal hg_pos.le
  rw [hrate_eq, ← ht_eq]
  exact hη ht_ne (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le ht_lt_ρ (min_le_right _ _))

end CramerCalculus

/-! ### Explicit Closed-Form Cramér Rate Evaluations -/

section ExplicitCramerRates

/-- **Bernoulli Cramér rate = Binary KL divergence.** For `p ∈ (0, 1)`, the Cramér rate function
of `bernoulliMeasure (1 : ℝ) 0 p` equals the binary Kullback–Leibler divergence on `[0, 1]` and
`∞` outside `[0, 1]`. -/
theorem cramerRate_bernoulli_binaryKL {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (x : ℝ) :
    cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) x =
      if hx : x ∈ Set.Icc (0 : ℝ) 1 then
        InformationTheory.klDiv (bernoulliMeasure true false ⟨x, hx⟩)
          (bernoulliMeasure true false p)
      else ∞ :=
  cramerRate_id_bernoulliMeasure hp0 hp1 x

/-- **Poisson Cramér rate for `x > 0`.** For rate `r > 0`, the Cramér rate of `Po(ℝ, r)` at
`x > 0` equals `ENNReal.ofReal (x * Real.log (x / r) - x + r)`. -/
theorem cramerRate_poisson_of_pos {r : ℝ≥0} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    cramerRate id Po(ℝ, r) x = ENNReal.ofReal (x * Real.log (x / (r : ℝ)) - x + (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.2 hr
  have hdom : integrableExpSet (id : ℝ → ℝ) Po(ℝ, r) = Set.univ :=
    integrableExpSet_id_map_cast_poissonMeasure r
  have hcgf : ∀ t : ℝ, cgf (id : ℝ → ℝ) Po(ℝ, r) t = (r : ℝ) * (Real.exp t - 1) :=
    fun t ↦ congrFun (cgf_id_map_cast_poissonMeasure r) t
  rw [cramerRate_def, hdom]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨t, _, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hcgf t]
    set u : ℝ := Real.exp t / (x / (r : ℝ))
    have hu_pos : 0 < u := div_pos (Real.exp_pos t) (div_pos hx hr_pos)
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hlog_eq : Real.log u = t - Real.log (x / (r : ℝ)) := by
      dsimp [u]; rw [Real.log_div (Real.exp_pos t).ne' (div_pos hx hr_pos).ne', Real.log_exp]
    have hmul : x * (t - Real.log (x / (r : ℝ))) ≤ x * (u - 1) :=
      mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog) hx.le
    have hxu : x * u = (r : ℝ) * Real.exp t := by
      dsimp [u]; field_simp [hx.ne', hr_pos.ne']
    nlinarith
  · refine le_sSup ⟨Real.log (x / (r : ℝ)), Set.mem_univ _, ?_⟩
    dsimp only
    rw [hcgf, Real.exp_log (div_pos hx hr_pos)]
    congr 1; field_simp [hr_pos.ne']; ring

/-- **Poisson Cramér rate at `x = 0`.** For any `r : ℝ≥0`, `cramerRate id Po(ℝ, r) 0 = r`. -/
theorem cramerRate_poisson_zero (r : ℝ≥0) :
    cramerRate id Po(ℝ, r) 0 = ENNReal.ofReal (r : ℝ) := by
  have hdom : integrableExpSet (id : ℝ → ℝ) Po(ℝ, r) = Set.univ :=
    integrableExpSet_id_map_cast_poissonMeasure r
  have hcgf : ∀ t : ℝ, cgf (id : ℝ → ℝ) Po(ℝ, r) t = (r : ℝ) * (Real.exp t - 1) :=
    fun t ↦ congrFun (cgf_id_map_cast_poissonMeasure r) t
  rw [cramerRate_def, hdom]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨t, _, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_zero, zero_sub, hcgf t]
    nlinarith [Real.exp_pos t, r.coe_nonneg]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
    · rw [← hr0, ENNReal.ofReal_zero]; exact zero_le
    · have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      set t : ℝ := Real.log ((ε : ℝ) / (r : ℝ))
      have hmem : ENNReal.ofReal (t * 0 - cgf (id : ℝ → ℝ) Po(ℝ, r) t) ≤
          sSup ((fun s : ℝ ↦ ENNReal.ofReal (s * 0 - cgf (id : ℝ → ℝ) Po(ℝ, r) s)) '' Set.univ) :=
        le_sSup ⟨t, Set.mem_univ t, rfl⟩
      have hval : t * 0 - cgf (id : ℝ → ℝ) Po(ℝ, r) t = (r : ℝ) - (ε : ℝ) := by
        rw [mul_zero, zero_sub, hcgf t]
        dsimp [t]; rw [Real.exp_log (div_pos hε_pos hr_pos)]
        field_simp [hr_pos.ne']; ring
      rw [hval] at hmem
      calc ENNReal.ofReal (r : ℝ)
          _ = ENNReal.ofReal (((r : ℝ) - (ε : ℝ)) + (ε : ℝ)) := by ring_nf
          _ ≤ ENNReal.ofReal ((r : ℝ) - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) :=
              ENNReal.ofReal_add_le
          _ ≤ sSup ((fun s : ℝ ↦ ENNReal.ofReal (s * 0 - cgf (id : ℝ → ℝ) Po(ℝ, r) s)) ''
                Set.univ) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add_left hmem _

/-- **Poisson Cramér rate for `x < 0`.** Since `Po(ℝ, r)` is supported on `[0, ∞)`, its Cramér
rate equals `∞` at every `x < 0`. -/
theorem cramerRate_poisson_of_neg (r : ℝ≥0) {x : ℝ} (hx : x < 0) :
    cramerRate id Po(ℝ, r) x = ∞ := by
  have hdom : integrableExpSet (id : ℝ → ℝ) Po(ℝ, r) = Set.univ :=
    integrableExpSet_id_map_cast_poissonMeasure r
  have hcgf : ∀ t : ℝ, cgf (id : ℝ → ℝ) Po(ℝ, r) t = (r : ℝ) * (Real.exp t - 1) :=
    fun t ↦ congrFun (cgf_id_map_cast_poissonMeasure r) t
  rw [cramerRate_def, hdom, eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  lift b to ℝ≥0 using ne_top_of_lt hb
  set t : ℝ := -(((b : ℝ) + 1) / (-x))
  have hnegx : 0 < -x := neg_pos.2 hx
  have ht_nonpos : t ≤ 0 := neg_nonpos.2 (div_nonneg (by positivity) hnegx.le)
  have hexp_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht_nonpos
  have hcgf_le : cgf (id : ℝ → ℝ) Po(ℝ, r) t ≤ 0 := by
    rw [hcgf t]; nlinarith [r.coe_nonneg]
  have htx : t * x = (b : ℝ) + 1 := by
    dsimp [t]; field_simp [hx.ne, hnegx.ne']
  have hlt : (b : ℝ≥0∞) < ENNReal.ofReal (t * x - cgf (id : ℝ → ℝ) Po(ℝ, r) t) := by
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (by linarith [b.coe_nonneg])]
    linarith
  exact hlt.trans_le (le_sSup ⟨t, Set.mem_univ t, rfl⟩)

/-- **Full closed-form Poisson Cramér rate** for `r > 0`. -/
theorem cramerRate_poisson {r : ℝ≥0} (hr : 0 < r) (x : ℝ) :
    cramerRate id Po(ℝ, r) x =
      if 0 < x then ENNReal.ofReal (x * Real.log (x / (r : ℝ)) - x + (r : ℝ))
      else if x = 0 then ENNReal.ofReal (r : ℝ) else ∞ := by
  split_ifs with hpos hzero
  · exact cramerRate_poisson_of_pos hr hpos
  · rw [hzero]; exact cramerRate_poisson_zero r
  · exact cramerRate_poisson_of_neg r (lt_of_le_of_ne (not_lt.1 hpos) hzero)

/-- **Closed-form Exponential Cramér rate** for rate `r > 0`. -/
theorem cramerRate_exponential {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cramerRate id (expMeasure r) x =
      if 0 < x then ENNReal.ofReal (r * x - 1 - Real.log (r * x)) else ∞ :=
  cramerRate_id_expMeasure hr x

/-- **Closed-form Gaussian Cramér rate** for mean `m : ℝ` and positive variance `v : ℝ≥0`. -/
theorem cramerRate_gaussian_sq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cramerRate id (gaussianReal m v) x = ENNReal.ofReal ((x - m) ^ 2 / (2 * (v : ℝ))) :=
  cramerRate_id_gaussianReal m hv x

end ExplicitCramerRates

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)

private lemma inv_nat_add_one_pos :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
  Eventually.of_forall fun n ↦ inv_pos.2 (Nat.cast_add_one_pos n)

/-- Non-vacuity witness for `tiltedMeasure_ldp_rateShift_boundedContinuous`: tilting the Dirac
sequence at `0` by the bounded continuous function `x ↦ Real.arctan x` yields probability measures
satisfying the full good-rate LDP with shifted rate `tiltedRate`. -/
theorem tiltedMeasure_dirac_witness :
    let F : ℝ →ᵇ ℝ :=
      ⟨⟨Real.arctan, Real.continuous_arctan⟩, Real.pi, fun x y ↦ by
        rw [Real.dist_eq]
        have hx := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
        have hy := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
        linarith [abs_sub_le (Real.arctan x) 0 (Real.arctan y),
          show |Real.arctan x - 0| = |Real.arctan x| by simp,
          show |0 - Real.arctan y| = |Real.arctan y| by simp]⟩
    let I : ℝ → ℝ≥0∞ := Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ ∞)
    (∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (gibbsTiltMeasure ((n + 1 : ℝ≥0))⁻¹
      (Measure.dirac (0 : ℝ)) F)) ∧
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ gibbsTiltMeasure ((n + 1 : ℝ≥0))⁻¹ (Measure.dirac (0 : ℝ)) F)
      (tiltedRate I F) ∧
    IsGoodRateFunction (tiltedRate I F) := by
  intro F I
  have hI_good : IsGoodRateFunction I :=
    (hasWeakLDP_dirac_real (0 : ℝ)).isGoodRateFunction_of_isExponentiallyTight
      (isExponentiallyTight_dirac_real (0 : ℝ))
  exact tiltedMeasure_ldp_rateShift_boundedContinuous tendsto_inv_nat_add_one inv_nat_add_one_pos
    (hasLDP_dirac_real (0 : ℝ)) hI_good F

/-- Non-vacuity witness for `product_ldp_sumRate`: the product of two independent centered Gaussian
sequences `𝒩(0, (n+1)⁻¹)` on `ℝ × ℝ` satisfies the full LDP with good quadratic sum rate
`(x, y) ↦ (x^2 + y^2) / 2`. -/
theorem product_ldp_gaussian_witness :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹).prod (gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹))
      (sumRate (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2))
        (fun y : ℝ ↦ ENNReal.ofReal (y ^ 2 / 2))) ∧
    IsGoodRateFunction (sumRate (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2))
      (fun y : ℝ ↦ ENNReal.ofReal (y ^ 2 / 2))) := by
  have ht : IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹) := by
    refine isExponentiallyTight_of_tendsto_cgf (Λ := fun t : ℝ ↦ t ^ 2 / 2) inv_nat_add_one_pos
      tendsto_inv_nat_add_one (fun t ↦ Eventually.of_forall fun n ↦
        integrable_exp_mul_gaussianReal _)
      (fun t ↦ ?_)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp only
    rw [cgf, congrFun mgf_id_gaussianReal, Real.log_exp]
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, zero_mul,
      zero_add]
    field_simp [hn]
  exact product_ldp_sumRate tendsto_inv_nat_add_one hasLDP_gaussianReal_inv
    hasLDP_gaussianReal_inv ht ht

/-- Non-vacuity witness for `cramerRate_local_quadratic_cov` on the unit-rate Poisson law
`Po(ℝ, 1)`: `(cramerRate id Po(ℝ, 1) x).toReal / (x - 1)^2 → 1 / 2` as `x → 1`, `x ≠ 1`. -/
theorem cramerRate_local_quadratic_poisson_witness :
    Tendsto (fun x : ℝ ↦ (cramerRate id Po(ℝ, (1 : ℝ≥0)) x).toReal / (x - 1) ^ 2)
      (𝓝[≠] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (id : ℝ → ℝ) Po(ℝ, (1 : ℝ≥0))) := by
    have hdom : integrableExpSet (id : ℝ → ℝ) Po(ℝ, (1 : ℝ≥0)) = Set.univ :=
      integrableExpSet_id_map_cast_poissonMeasure (1 : ℝ≥0)
    rw [hdom, interior_univ]; trivial
  have hmean : (Po(ℝ, (1 : ℝ≥0)))[id] = 1 := by
    simp [integral_id_map_cast_poissonMeasure]
  have hvar : Var[id; Po(ℝ, (1 : ℝ≥0))] = 1 := by
    simp [variance_id_map_cast_poissonMeasure]
  have hres := cramerRate_local_quadratic_cov h0 (by rw [hvar]; norm_num)
  simpa [hmean, hvar] using hres

/-- Non-vacuity witness for `bryc_inverse_varadhan_ldp`: the Dirac sequence at `0` on `ℝ` has
limiting Laplace functional `Λ f = f 0`, recovering the Dirac LDP and good rate function
`brycRate (fun f ↦ f 0)`. -/
theorem bryc_inverse_varadhan_dirac_witness :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))
      (brycRate (fun f : ℝ →ᵇ ℝ ↦ f 0)) ∧
    IsGoodRateFunction (brycRate (fun f : ℝ →ᵇ ℝ ↦ f 0)) ∧
    ∀ f : ℝ →ᵇ ℝ, ((f 0 : ℝ) : EReal) = varadhanDual (brycRate (fun f : ℝ →ᵇ ℝ ↦ f 0)) f :=
  bryc_inverse_varadhan_ldp tendsto_inv_nat_add_one inv_nat_add_one_pos
    (isExponentiallyTight_dirac_real (0 : ℝ)) (fun f ↦ tendsto_varadhan_dirac_real (0 : ℝ) f)

end NonVacuityWitnesses

end ProbabilityTheory.LDPTransfer
