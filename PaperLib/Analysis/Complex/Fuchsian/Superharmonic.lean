module

public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height

/-!
# Superharmonic Functions and Cofinite Fuchsian Groups

This module develops the circle super-mean-value theory of `PSL(2, ℝ)`-invariant superharmonic
functions on the complex upper half-plane `ℍ` and proves that every bounded-below `Γ`-invariant
superharmonic function for a cofinite Fuchsian group `Γ ≤ PSL(2, ℝ)` is constant.

## Main declarations

* `Fuchsian.circlePt_im_pos`: points on a circle of radius `0 ≤ r < z.im` around `z : ℍ` remain in
  `ℍ`.
* `Fuchsian.HasCircleSuperMeanValue`, `Fuchsian.HasCircleSuperMeanValue.rpow`,
  `Fuchsian.HasCircleSuperMeanValue.integral`: continuous functions on `ℍ` satisfying the circle
  super-mean-value inequality, closed under nonnegative linear combinations, `t ↦ t ^ D` for
  `0 ≤ D ≤ 1`, and finite-measure integration.
* `Fuchsian.circleAverage_im`, `Fuchsian.circleAverage_im_div_normSq`: exact circle mean-value
  identities for the vertical height `z.im` and boundary Poisson kernels `z.im / ‖z - x₀‖ ^ 2`.
* `Fuchsian.IsSuperharmonicOnUpperHalfPlane`, `Fuchsian.isSuperharmonic_im_rpow`,
  `Fuchsian.isSuperharmonic_poisson_rpow`, `Fuchsian.exists_pos_nonconst_isSuperharmonic`,
  `Fuchsian.exists_not_isSuperharmonic`: `PSL(2, ℝ)`-invariant circle super-mean-value functions
  on `ℍ`, superharmonicity of fractional powers of `z.im` and Poisson kernels, and positive and
  negative witnesses on `ℍ`.
* `Fuchsian.eq_const_of_hasCircleSuperMeanValue_of_isMinOn`,
  `Fuchsian.eq_const_of_hasCircleSuperMeanValue_of_exists_min`: strong minimum principle on
  connected open subsets of `ℍ` and globally on `ℍ`.
* `Fuchsian.le_of_periodic_hasCircleSuperMeanValue_horodisc`: horodisc barrier principle for
  periodic bounded-below circle super-mean-value functions.
* `Fuchsian.eq_const_of_isCofinite_isSuperharmonic`: every bounded-below `Γ`-invariant
  superharmonic function on `ℍ` for a cofinite Fuchsian group `Γ ≤ PSL(2, ℝ)` is constant.

## Source correspondence

Classical potential theory on hyperbolic Riemann surfaces and cofinite Fuchsian groups; see
Lars V. Ahlfors and Leo Sario, *Riemann Surfaces*, Princeton University Press, 1960, Chapter IV,
Dennis Sullivan, *The density at infinity of a discrete group of hyperbolic motions*, Publications
Mathématiques de l'IHÉS 50 (1979), 171–202, and Peter J. Nicholls, *The Ergodic Theory of Discrete
Groups*, London Mathematical Society Lecture Note Series 143, Cambridge University Press, 1989.
-/

public section

open Complex MeasureTheory Metric MulAction Real Set TauCeti UpperHalfPlane
open scoped MatrixGroups OnePoint Topology

namespace Fuchsian

/-! ### 1. Circle super-mean-value and superharmonic functions on `ℍ` -/

/-- Every point on the Euclidean circle of nonnegative radius `r < z.im` centered at `z : ℍ` has
strictly positive imaginary part, hence lies in `ℍ`. -/
theorem circlePt_im_pos {z : ℍ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < z.im) (θ : ℝ) :
    0 < ((z : ℂ) + r * Complex.exp (θ * Complex.I)).im := by
  have hsin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  have hexp : (Complex.exp (θ * Complex.I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
  simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hexp, zero_mul, add_zero]
  nlinarith

/-- A continuous real-valued function `u : ℍ → ℝ` satisfies the Euclidean circle super-mean-value
property on `ℍ` if for every center `z : ℍ` and radius `0 < r < z.im`, its average over the
circle of radius `r` around `z` is at most `u z`. -/
def HasCircleSuperMeanValue (u : ℍ → ℝ) : Prop :=
  Continuous u ∧
    ∀ (z : ℍ) (r : ℝ) (hr0 : 0 < r) (hr : r < z.im),
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            u ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩ ≤
        u z

theorem hasCircleSuperMeanValue_def (u : ℍ → ℝ) :
    HasCircleSuperMeanValue u =
      (Continuous u ∧
        ∀ (z : ℍ) (r : ℝ) (hr0 : 0 < r) (hr : r < z.im),
          (2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                u ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩ ≤
            u z) := by rfl

@[grind =]
theorem hasCircleSuperMeanValue_iff {u : ℍ → ℝ} :
    HasCircleSuperMeanValue u ↔
      Continuous u ∧
        ∀ (z : ℍ) (r : ℝ) (hr0 : 0 < r) (hr : r < z.im),
          (2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                u ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩ ≤
            u z := Iff.rfl

/-- A function `u : ℍ → ℝ` is superharmonic on `ℍ` (in the `PSL(2, ℝ)`-invariant circle
super-mean-value sense) if every `PSL(2, ℝ)`-translate `z ↦ u (σ • z)` satisfies the Euclidean
circle super-mean-value property. -/
def IsSuperharmonicOnUpperHalfPlane (u : ℍ → ℝ) : Prop :=
  ∀ σ : PSL(2, ℝ), HasCircleSuperMeanValue (fun z ↦ u (σ • z))

theorem isSuperharmonicOnUpperHalfPlane_def (u : ℍ → ℝ) :
    IsSuperharmonicOnUpperHalfPlane u =
      ∀ σ : PSL(2, ℝ), HasCircleSuperMeanValue (fun z ↦ u (σ • z)) := by rfl

@[grind =]
theorem isSuperharmonicOnUpperHalfPlane_iff {u : ℍ → ℝ} :
    IsSuperharmonicOnUpperHalfPlane u ↔
      ∀ σ : PSL(2, ℝ), HasCircleSuperMeanValue (fun z ↦ u (σ • z)) := Iff.rfl

/-- Every superharmonic function on `ℍ` satisfies the Euclidean circle super-mean-value property. -/
theorem IsSuperharmonicOnUpperHalfPlane.hasCircleSuperMeanValue {u : ℍ → ℝ}
    (hu : IsSuperharmonicOnUpperHalfPlane u) : HasCircleSuperMeanValue u := by
  simpa only [isSuperharmonicOnUpperHalfPlane_iff, one_smul] using hu 1

/-- Every superharmonic function on `ℍ` is continuous. -/
theorem IsSuperharmonicOnUpperHalfPlane.continuous {u : ℍ → ℝ}
    (hu : IsSuperharmonicOnUpperHalfPlane u) : Continuous u :=
  hu.hasCircleSuperMeanValue.1

/-- `IsSuperharmonicOnUpperHalfPlane` is invariant under precomposition by `PSL(2, ℝ)`. -/
@[simp]
theorem isSuperharmonicOnUpperHalfPlane_comp_smul {u : ℍ → ℝ} (g : PSL(2, ℝ)) :
    IsSuperharmonicOnUpperHalfPlane (fun z ↦ u (g • z)) ↔ IsSuperharmonicOnUpperHalfPlane u := by
  constructor
  · intro h σ
    have hσ := h (g⁻¹ * σ)
    simpa only [mul_smul, smul_inv_smul] using hσ
  · intro h σ
    simpa only [mul_smul] using h (g * σ)

/-- Precomposing a superharmonic function on `ℍ` with an element of `PSL(2, ℝ)` preserves
superharmonicity. -/
theorem IsSuperharmonicOnUpperHalfPlane.comp_smul {u : ℍ → ℝ}
    (hu : IsSuperharmonicOnUpperHalfPlane u) (g : PSL(2, ℝ)) :
    IsSuperharmonicOnUpperHalfPlane (fun z ↦ u (g • z)) :=
  (isSuperharmonicOnUpperHalfPlane_comp_smul g).mpr hu

private lemma continuous_circlePt {z : ℍ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < z.im) :
    Continuous (fun θ : ℝ ↦
      (⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0 hr θ⟩ : ℍ)) :=
  Continuous.upperHalfPlaneMk (by fun_prop) (circlePt_im_pos hr0 hr)

/-- Constant functions satisfy `HasCircleSuperMeanValue`. -/
@[simp]
theorem hasCircleSuperMeanValue_const (c : ℝ) : HasCircleSuperMeanValue (fun _ ↦ c) := by
  refine ⟨continuous_const, fun z r hr0 hr ↦ ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Constant functions are superharmonic on `ℍ`. -/
@[simp]
theorem isSuperharmonicOnUpperHalfPlane_const (c : ℝ) :
    IsSuperharmonicOnUpperHalfPlane (fun _ ↦ c) :=
  fun _ ↦ hasCircleSuperMeanValue_const c

/-- `HasCircleSuperMeanValue` is closed under pointwise addition. -/
theorem HasCircleSuperMeanValue.add {u v : ℍ → ℝ}
    (hu : HasCircleSuperMeanValue u) (hv : HasCircleSuperMeanValue v) :
    HasCircleSuperMeanValue (fun z ↦ u z + v z) := by
  refine ⟨hu.1.add hv.1, fun z r hr0 hr ↦ ?_⟩
  have hcont := continuous_circlePt hr0.le hr
  have hui : IntervalIntegrable
      (fun θ ↦ u ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩)
      volume 0 (2 * Real.pi) :=
    (hu.1.comp hcont).intervalIntegrable _ _
  have hvi : IntervalIntegrable
      (fun θ ↦ v ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩)
      volume 0 (2 * Real.pi) :=
    (hv.1.comp hcont).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hui hvi, mul_add]
  exact add_le_add (hu.2 z r hr0 hr) (hv.2 z r hr0 hr)

/-- `IsSuperharmonicOnUpperHalfPlane` is closed under pointwise addition. -/
theorem IsSuperharmonicOnUpperHalfPlane.add {u v : ℍ → ℝ}
    (hu : IsSuperharmonicOnUpperHalfPlane u) (hv : IsSuperharmonicOnUpperHalfPlane v) :
    IsSuperharmonicOnUpperHalfPlane (fun z ↦ u z + v z) :=
  fun σ ↦ (hu σ).add (hv σ)

/-- `HasCircleSuperMeanValue` is closed under nonnegative scalar multiplication. -/
theorem HasCircleSuperMeanValue.smul {u : ℍ → ℝ} (hu : HasCircleSuperMeanValue u)
    {c : ℝ} (hc : 0 ≤ c) : HasCircleSuperMeanValue (fun z ↦ c * u z) := by
  refine ⟨continuous_const.mul hu.1, fun z r hr0 hr ↦ ?_⟩
  rw [intervalIntegral.integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu.2 z r hr0 hr) hc

/-- `IsSuperharmonicOnUpperHalfPlane` is closed under nonnegative scalar multiplication. -/
theorem IsSuperharmonicOnUpperHalfPlane.smul {u : ℍ → ℝ}
    (hu : IsSuperharmonicOnUpperHalfPlane u) {c : ℝ} (hc : 0 ≤ c) :
    IsSuperharmonicOnUpperHalfPlane (fun z ↦ c * u z) :=
  fun σ ↦ (hu σ).smul hc

/-- Concave power stability for `HasCircleSuperMeanValue`: if `u ≥ 0` satisfies the circle
super-mean-value inequality and `0 ≤ D ≤ 1`, then `z ↦ u z ^ D` also satisfies
`HasCircleSuperMeanValue`. -/
theorem HasCircleSuperMeanValue.rpow {u : ℍ → ℝ} (hu : HasCircleSuperMeanValue u)
    (hunn : ∀ z : ℍ, 0 ≤ u z) {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    HasCircleSuperMeanValue (fun z ↦ u z ^ D) := by
  refine ⟨hu.1.rpow_const fun _ ↦ Or.inr hD0, fun z r hr0 hr ↦ ?_⟩
  let f : ℝ → ℝ := fun θ ↦
    u ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩
  have hf_cont : Continuous f := hu.1.comp (continuous_circlePt hr0.le hr)
  have hf_nn : ∀ θ, 0 ≤ f θ := fun θ ↦ hunn _
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ D) := Real.concaveOn_rpow hD0 hD1
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ D) (Ici 0) :=
    continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr hD0
  have hvol0 : volume (Ioc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hvolt : volume (Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hjensen := hconc.le_map_set_average hg_cont isClosed_Ici hvol0 hvolt
    (Filter.Eventually.of_forall hf_nn) hf_cont.integrableOn_Ioc
    ((hf_cont.rpow_const fun _ ↦ Or.inr hD0).integrableOn_Ioc)
  have hav_eq : ∀ g : ℝ → ℝ,
      (⨍ θ in Ioc (0 : ℝ) (2 * Real.pi), g θ) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    intro g
    rw [setAverage_eq, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hav_eq, hav_eq] at hjensen
  have havg_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hf_nn θ)
  exact hjensen.trans (Real.rpow_le_rpow havg_nn (hu.2 z r hr0 hr) hD0)

/-- Concave power stability for `IsSuperharmonicOnUpperHalfPlane`: if `u ≥ 0` is superharmonic on
`ℍ` and `0 ≤ D ≤ 1`, then `z ↦ u z ^ D` is superharmonic on `ℍ`. -/
theorem IsSuperharmonicOnUpperHalfPlane.rpow {u : ℍ → ℝ}
    (hu : IsSuperharmonicOnUpperHalfPlane u) (hunn : ∀ z : ℍ, 0 ≤ u z)
    {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    IsSuperharmonicOnUpperHalfPlane (fun z ↦ u z ^ D) :=
  fun σ ↦ (hu σ).rpow (fun z ↦ hunn (σ • z)) hD0 hD1

/-- Parametric integration stability for `HasCircleSuperMeanValue`: if `F : α → ℍ → ℝ` is a family
of circle super-mean-value functions measurable in `a` and locally dominated by an integrable bound
with respect to a measure `μ` (for instance any finite measure when `F` is locally bounded), then
`z ↦ ∫ a, F a z ∂μ` satisfies `HasCircleSuperMeanValue`. -/
theorem HasCircleSuperMeanValue.integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {F : α → ℍ → ℝ} (hF : ∀ a, HasCircleSuperMeanValue (F a))
    (hmeas : ∀ z, Measurable (fun a ↦ F a z))
    (hdom : ∀ K : Set ℍ, IsCompact K →
      ∃ B : α → ℝ, Integrable B μ ∧ ∀ z ∈ K, ∀ᵐ a ∂μ, |F a z| ≤ B a) :
    HasCircleSuperMeanValue (fun z ↦ ∫ a, F a z ∂μ) := by
  have hcont : Continuous (fun z ↦ ∫ a, F a z ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨B, hBi, hB⟩ := hdom (Metric.closedBall z₀ 1) (isCompact_closedBall z₀ 1)
    refine MeasureTheory.continuousAt_of_dominated
      (Filter.Eventually.of_forall fun z ↦ (hmeas z).aestronglyMeasurable) ?_ hBi
      (Filter.Eventually.of_forall fun a ↦ (hF a).1.continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds z₀ one_pos] with z hz
    filter_upwards [hB z hz] with a ha
    simpa only [Real.norm_eq_abs] using ha
  refine ⟨hcont, fun z r hr0 hr ↦ ?_⟩
  let γ : ℝ → ℍ := fun θ ↦
    ⟨(z : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr0.le hr θ⟩
  have hγ : Continuous γ := continuous_circlePt hr0.le hr
  have hK : IsCompact (γ '' Icc 0 (2 * Real.pi)) := isCompact_Icc.image hγ
  obtain ⟨B, hBi, hB⟩ := hdom (γ '' Icc 0 (2 * Real.pi) ∪ {z}) (hK.union isCompact_singleton)
  have hint_z : Integrable (fun a ↦ F a z) μ :=
    hBi.mono' (hmeas z).aestronglyMeasurable
      (by filter_upwards [hB z (Or.inr rfl)] with a ha; simpa using ha)
  let G : ℝ → α → ℝ := fun θ a ↦ F a (γ θ)
  let ν : Measure ℝ := volume.restrict (uIoc 0 (2 * Real.pi))
  have : IsFiniteMeasure ν :=
    ⟨by
      change (volume.restrict (uIoc 0 (2 * Real.pi))) univ < ⊤
      rw [Measure.restrict_apply_univ, uIoc_of_le Real.two_pi_pos.le]
      exact measure_Ioc_lt_top⟩
  have hG_sm : StronglyMeasurable (Function.uncurry G) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun a ↦ (hF a).1.comp hγ) (fun θ ↦ (hmeas (γ θ)).stronglyMeasurable)
  have hBm : AEStronglyMeasurable B μ := hBi.aestronglyMeasurable
  let B' : α → ℝ := hBm.mk B
  have hB'_sm : StronglyMeasurable B' := hBm.stronglyMeasurable_mk
  have hB'_eq : B =ᵐ[μ] B' := hBm.ae_eq_mk
  have hB'_int : Integrable B' μ := hBi.congr hB'_eq
  have hG_int : Integrable (Function.uncurry G) (ν.prod μ) := by
    have hB_prod : Integrable (fun p : ℝ × α ↦ B' p.2) (ν.prod μ) := hB'_int.comp_snd ν
    refine hB_prod.mono' hG_sm.aestronglyMeasurable ?_
    have hm : MeasurableSet {p : ℝ × α | ‖Function.uncurry G p‖ ≤ B' p.2} :=
      measurableSet_le hG_sm.norm.measurable (hB'_sm.measurable.comp measurable_snd)
    rw [Measure.ae_prod_iff_ae_ae hm, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact Ioc_subset_Icc_self hθ
    filter_upwards [hB (γ θ) (Or.inl ⟨θ, hθ', rfl⟩), hB'_eq] with a ha haB
    simpa only [Set.mem_ofPred_eq, Function.uncurry_apply_pair, G, Real.norm_eq_abs, ← haB] using ha
  rw [intervalIntegral_integral_swap hG_int, ← integral_const_mul]
  refine integral_mono ?_ hint_z fun a ↦ (hF a).2 z r hr0 hr
  exact (hG_int.integral_prod_right.const_mul (2 * Real.pi)⁻¹).congr
    (Filter.Eventually.of_forall fun a ↦ by
      simp only [G, ν, uIoc_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le, Function.uncurry_apply_pair])

/-- Parametric integration stability for `IsSuperharmonicOnUpperHalfPlane` against a measure `μ`. -/
theorem IsSuperharmonicOnUpperHalfPlane.integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {F : α → ℍ → ℝ} (hF : ∀ a, IsSuperharmonicOnUpperHalfPlane (F a))
    (hmeas : ∀ z, Measurable (fun a ↦ F a z))
    (hdom : ∀ K : Set ℍ, IsCompact K →
      ∃ B : α → ℝ, Integrable B μ ∧ ∀ z ∈ K, ∀ᵐ a ∂μ, |F a z| ≤ B a) :
    IsSuperharmonicOnUpperHalfPlane (fun z ↦ ∫ a, F a z ∂μ) := by
  intro σ
  refine HasCircleSuperMeanValue.integral (fun a ↦ hF a σ) (fun z ↦ hmeas (σ • z)) ?_
  intro K hK
  obtain ⟨B, hBi, hB⟩ := hdom ((σ • ·) '' K) (hK.image (continuous_const_smul σ))
  exact ⟨B, hBi, fun z hz ↦ hB (σ • z) ⟨z, hz, rfl⟩⟩

/-- Exact Euclidean circle mean-value identity for the imaginary part `z.im` on `ℍ`. -/
theorem circleAverage_im (z : ℍ) (r : ℝ) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((z : ℂ) + r * Complex.exp (θ * Complex.I)).im =
      z.im := by
  have hfun : (fun θ : ℝ ↦ ((z : ℂ) + r * Complex.exp (θ * Complex.I)).im) =
      fun θ : ℝ ↦ z.im + r * Real.sin θ := by
    ext θ
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
    ((Real.continuous_sin.const_mul r).intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self,
    mul_zero, add_zero, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Exact Euclidean circle mean-value identity for the upper-half-plane Poisson kernel
`w ↦ w.im / ‖w - x₀‖ ^ 2` on any circle of radius `0 < r < z.im` centered at `z : ℍ`. -/
theorem circleAverage_im_div_normSq (x₀ : ℝ) (z : ℍ) {r : ℝ} (hr0 : 0 < r) (hr : r < z.im) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((z : ℂ) + r * Complex.exp (θ * Complex.I)).im /
            ‖(z : ℂ) + r * Complex.exp (θ * Complex.I) - x₀‖ ^ 2 =
      z.im / ‖(z : ℂ) - x₀‖ ^ 2 := by
  let f : ℂ → ℂ := fun w ↦ -(w - x₀)⁻¹
  have hne : ∀ w ∈ closedBall (z : ℂ) |r|, w - (x₀ : ℂ) ≠ 0 := by
    intro w hw h0
    rw [sub_eq_zero] at h0
    subst h0
    rw [mem_closedBall, abs_of_pos hr0, Complex.dist_eq] at hw
    have him : |((x₀ : ℂ) - z).im| ≤ ‖(x₀ : ℂ) - z‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_sub, abs_neg] at him
    rw [abs_of_pos z.im_pos] at him
    linarith
  have hcont : ContinuousOn f (closedBall (z : ℂ) |r|) :=
    (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hne).neg
  have hdiff : ∀ w ∈ ball (z : ℂ) |r| \ (∅ : Set ℂ), DifferentiableAt ℂ f w := by
    intro w hw
    exact (DifferentiableAt.inv (differentiableAt_id.sub_const (x₀ : ℂ))
      (hne w (ball_subset_closedBall hw.1))).neg
  have hmv : Real.circleAverage f z r = f z :=
    circleAverage_of_differentiable_on_off_countable countable_empty hcont hdiff
  have hci : CircleIntegrable f z r :=
    (hcont.mono (sphere_subset_closedBall.trans (by simp))).circleIntegrable'
  have him_mv : Real.circleAverage (Complex.imCLM ∘ f) z r = Complex.imCLM (f z) := by
    rw [Complex.imCLM.circleAverage_comp_comm hci, hmv]
  have him_eq : ∀ w : ℂ, (f w).im = w.im / ‖w - x₀‖ ^ 2 := by
    intro w
    simp only [f, Complex.neg_im, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      neg_div, neg_neg, Complex.normSq_eq_norm_sq]
  simpa only [Real.circleAverage_def, circleMap, smul_eq_mul, Function.comp_apply,
    Complex.imCLM_apply, him_eq, UpperHalfPlane.coe_im] using him_mv

/-- Linear combinations `z ↦ a * z.im + b` are harmonic on `ℍ`, hence both they and their negatives
satisfy `HasCircleSuperMeanValue`. -/
theorem hasCircleSuperMeanValue_im : HasCircleSuperMeanValue (fun z : ℍ ↦ z.im) :=
  ⟨UpperHalfPlane.continuous_im, fun z r _ _ ↦ (circleAverage_im z r).le⟩

/-- The negative imaginary part `z ↦ -z.im` also satisfies `HasCircleSuperMeanValue`. -/
theorem hasCircleSuperMeanValue_neg_im : HasCircleSuperMeanValue (fun z : ℍ ↦ -z.im) := by
  refine ⟨UpperHalfPlane.continuous_im.neg, fun z r _ _ ↦ ?_⟩
  simp only [intervalIntegral.integral_neg, mul_neg, neg_le_neg_iff]
  exact (circleAverage_im z r).ge

/-- Every boundary Poisson kernel `z ↦ z.im / ‖(z : ℂ) - x₀‖ ^ 2` satisfies
`HasCircleSuperMeanValue` on `ℍ`. -/
theorem hasCircleSuperMeanValue_poisson (x₀ : ℝ) :
    HasCircleSuperMeanValue (fun z : ℍ ↦ z.im / ‖(z : ℂ) - x₀‖ ^ 2) := by
  have hne : ∀ z : ℍ, ‖(z : ℂ) - x₀‖ ^ 2 ≠ 0 := by
    intro z
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ ?_)
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero,
      Complex.zero_im] at him
    exact z.im_pos.ne' him
  refine ⟨UpperHalfPlane.continuous_im.div
    (((UpperHalfPlane.continuous_coe.sub continuous_const).norm).pow 2) hne,
    fun z r hr0 hr ↦ (circleAverage_im_div_normSq x₀ z hr0 hr).le⟩

/-- For every `σ : PSL(2, ℝ)`, the transformed height `z ↦ (σ • z).im` satisfies
`HasCircleSuperMeanValue`, hence `z ↦ z.im` is superharmonic on `ℍ`. -/
theorem isSuperharmonic_im : IsSuperharmonicOnUpperHalfPlane (fun z : ℍ ↦ z.im) := by
  intro σ
  by_cases hσ : σ • (∞ : OnePoint ℝ) = ∞
  · obtain ⟨μ, hμ, c, hc⟩ := TauCeti.UpperHalfPlane.exists_coe_smul_eq_mul_add_of_smul_infty hσ
    have heq : (fun z : ℍ ↦ (σ • z).im) = fun z : ℍ ↦ μ * z.im := by
      ext z
      rw [← UpperHalfPlane.coe_im, hc z]
      simp
    rw [heq]
    exact hasCircleSuperMeanValue_im.smul hμ.le
  · obtain ⟨ξ, hξ⟩ := TauCeti.UpperHalfPlane.exists_smul_coe_eq_infty hσ
    obtain ⟨c, hc, hgc⟩ := TauCeti.UpperHalfPlane.exists_im_smul_eq_div_of_smul_coe_eq_infty hξ
    have heq : (fun z : ℍ ↦ (σ • z).im) = fun z : ℍ ↦ c⁻¹ * (z.im / ‖(z : ℂ) - ξ‖ ^ 2) := by
      ext z
      rw [hgc z, Complex.normSq_eq_norm_sq, div_mul_eq_div_div_swap, div_eq_inv_mul]
    rw [heq]
    exact (hasCircleSuperMeanValue_poisson ξ).smul (inv_nonneg.mpr hc.le)

/-- Fractional powers `z ↦ z.im ^ D` with `0 ≤ D ≤ 1` are superharmonic on `ℍ`. -/
theorem isSuperharmonic_im_rpow {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    IsSuperharmonicOnUpperHalfPlane (fun z : ℍ ↦ z.im ^ D) :=
  isSuperharmonic_im.rpow (fun z ↦ z.im_pos.le) hD0 hD1

/-- Fractional powers of boundary Poisson kernels `z ↦ (z.im / ‖(z : ℂ) - x₀‖ ^ 2) ^ D` with
`0 ≤ D ≤ 1` are superharmonic on `ℍ`. -/
theorem isSuperharmonic_poisson_rpow (x₀ : ℝ) {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    IsSuperharmonicOnUpperHalfPlane (fun z : ℍ ↦ (z.im / ‖(z : ℂ) - x₀‖ ^ 2) ^ D) := by
  let S : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, -x₀]], by simp [Matrix.det_fin_two]⟩
  let g : PSL(2, ℝ) := S
  have hg_im : ∀ z : ℍ, (g • z).im = z.im / ‖(z : ℂ) - x₀‖ ^ 2 := by
    intro z
    have hcoe : ((g • z : ℍ) : ℂ) = -((z : ℂ) - x₀)⁻¹ := by
      rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [S, sub_eq_add_neg, div_eq_mul_inv]
    rw [← UpperHalfPlane.coe_im, hcoe, Complex.neg_im, Complex.inv_im, Complex.sub_im,
      UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero, neg_div, neg_neg,
      Complex.normSq_eq_norm_sq]
  have heq : (fun z : ℍ ↦ (z.im / ‖(z : ℂ) - x₀‖ ^ 2) ^ D) = fun z : ℍ ↦ (g • z).im ^ D := by
    ext z
    rw [hg_im z]
  rw [heq]
  exact (isSuperharmonic_im_rpow hD0 hD1).comp_smul g

/-- Non-vacuity and sharpness witness on `ℍ`: `z ↦ z.im ^ (1 / 2 : ℝ)` is a strictly positive,
nonconstant superharmonic function on `ℍ`, showing both that `IsSuperharmonicOnUpperHalfPlane`
admits nonconstant positive instances and that cofiniteness in
`eq_const_of_isCofinite_isSuperharmonic` cannot be dropped (for instance for `Γ = ⊥`). -/
theorem exists_pos_nonconst_isSuperharmonic :
    ∃ u : ℍ → ℝ, IsSuperharmonicOnUpperHalfPlane u ∧ (∀ z : ℍ, 0 < u z) ∧
      ∃ z w : ℍ, u z ≠ u w := by
  let w : ℍ := ⟨((4 : ℝ) : ℂ) * Complex.I, by simp⟩
  refine ⟨fun z ↦ z.im ^ (1 / 2 : ℝ), isSuperharmonic_im_rpow (by positivity) (by norm_num),
    fun z ↦ Real.rpow_pos_of_pos z.im_pos _, UpperHalfPlane.I, w, ?_⟩
  have hw : w.im = 4 := by simp [w]
  simp only [UpperHalfPlane.I_im, Real.one_rpow, hw]
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Non-tautology witness on `ℍ`: `z ↦ z.im ^ 2` is strictly subharmonic and fails
`HasCircleSuperMeanValue` (hence fails `IsSuperharmonicOnUpperHalfPlane`). -/
theorem exists_not_isSuperharmonic :
    ∃ u : ℍ → ℝ, Continuous u ∧ ¬ HasCircleSuperMeanValue u ∧
      ¬ IsSuperharmonicOnUpperHalfPlane u := by
  have hnot : ¬ HasCircleSuperMeanValue (fun z : ℍ ↦ z.im ^ 2) := by
    intro hsmv
    let z₀ : ℍ := ⟨((2 : ℝ) : ℂ) * Complex.I, by simp⟩
    have hz₀ : z₀.im = 2 := by simp [z₀]
    have hle := hsmv.2 z₀ 1 one_pos (by simp [hz₀])
    have hfun : (fun θ : ℝ ↦
        ((⟨(z₀ : ℂ) + (1 : ℝ) * Complex.exp (θ * Complex.I),
          circlePt_im_pos zero_le_one (by simp [hz₀]) θ⟩ : ℍ).im) ^ 2) =
        fun θ : ℝ ↦ (4 + Real.sin θ ^ 2) + 4 * Real.sin θ := by
      ext θ; simp [hz₀, Complex.exp_ofReal_mul_I_im]; ring
    rw [hfun] at hle
    have hsin2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.pow 2).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ 4 + Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const.add hsin2
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ 4 * Real.sin θ) volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.const_mul 4).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_add intervalIntegrable_const hsin2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_sin_sq,
      intervalIntegral.integral_const_mul, integral_sin, Real.sin_zero, Real.sin_two_pi,
      Real.cos_zero, Real.cos_two_pi] at hle
    have hinv : (2 * Real.pi)⁻¹ * (2 * Real.pi * 4 + (0 * 1 - 0 * 1 + 2 * Real.pi - 0) / 2 +
        4 * (1 - 1)) = 9 / 2 := by field_simp [Real.pi_pos.ne']; ring
    dsimp only at hle
    rw [hinv, hz₀] at hle
    norm_num at hle
  exact ⟨fun z ↦ z.im ^ 2, UpperHalfPlane.continuous_im.pow 2, hnot,
    fun h ↦ hnot h.hasCircleSuperMeanValue⟩

/-! ### 2. Strong minimum principle on connected open subsets of `ℍ` -/

/-- **Strong minimum principle on connected open subsets of `ℍ`**: if `U ⊆ ℍ` is open and
preconnected, `u : ℍ → ℝ` satisfies the Euclidean circle super-mean-value inequality around every
point of `U`, and `u` attains a minimum on `U` at `z₀ ∈ U`, then `u` is constant on `U`. -/
theorem eq_const_of_hasCircleSuperMeanValue_of_isMinOn {U : Set ℍ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {u : ℍ → ℝ} (hu : HasCircleSuperMeanValue u) {z₀ : ℍ}
    (hz₀ : z₀ ∈ U) (hmin : ∀ z ∈ U, u z₀ ≤ u z) :
    ∀ z ∈ U, u z = u z₀ := by
  let M : Set ℍ := {z ∈ U | u z = u z₀}
  suffices hsub : U ⊆ M from fun z hz ↦ (hsub hz).2
  have hM_open : IsOpen M := by
    rw [isOpen_iff_forall_mem_open]
    rintro z₁ ⟨hz₁U, hz₁eq⟩
    have hcoe_open : IsOpen (UpperHalfPlane.coe '' U) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU_open
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcoe_open (z₁ : ℂ) ⟨z₁, hz₁U, rfl⟩
    let ρ : ℝ := min δ z₁.im
    have hρ : 0 < ρ := lt_min hδ z₁.im_pos
    let V : Set ℍ := UpperHalfPlane.coe ⁻¹' Metric.ball (z₁ : ℂ) ρ
    have hV_open : IsOpen V := isOpen_ball.preimage UpperHalfPlane.continuous_coe
    have hV_sub_U : V ⊆ U := by
      intro w hw
      have hw' : (w : ℂ) ∈ UpperHalfPlane.coe '' U :=
        hball (Metric.ball_subset_ball (min_le_left δ z₁.im) hw)
      rcases hw' with ⟨w', hw'U, hw'eq⟩
      rwa [← UpperHalfPlane.coe_injective hw'eq]
    refine ⟨V, fun w hw ↦ ⟨hV_sub_U hw, ?_⟩, hV_open, Metric.mem_ball_self hρ⟩
    rw [mem_preimage, Metric.mem_ball, Complex.dist_eq] at hw
    by_cases hr0 : ‖(w : ℂ) - z₁‖ = 0
    · rw [norm_eq_zero, sub_eq_zero] at hr0
      rw [UpperHalfPlane.coe_injective hr0, hz₁eq]
    · set r : ℝ := ‖(w : ℂ) - z₁‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (by rwa [← norm_ne_zero_iff])
      have hr_lt_im : r < z₁.im := hw.trans_le (min_le_right δ z₁.im)
      let γ : ℝ → ℍ := fun θ ↦
        ⟨(z₁ : ℂ) + r * Complex.exp (θ * Complex.I), circlePt_im_pos hr_pos.le hr_lt_im θ⟩
      have hγ_cont : Continuous γ := continuous_circlePt hr_pos.le hr_lt_im
      have hγ_mem_U : ∀ θ : ℝ, γ θ ∈ U := by
        intro θ
        apply hV_sub_U
        rw [mem_preimage, Metric.mem_ball, Complex.dist_eq]
        simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hw
      let g : ℝ → ℝ := fun θ ↦ u (γ θ) - u z₀
      have hg_cont : Continuous g := (hu.1.comp hγ_cont).sub continuous_const
      have hg_nn : ∀ θ : ℝ, 0 ≤ g θ := fun θ ↦ sub_nonneg.mpr (hmin (γ θ) (hγ_mem_U θ))
      have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ 0 := by
        have h1 := hu.2 z₁ r hr_pos hr_lt_im
        rw [hz₁eq] at h1
        have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), u (γ θ) ≤ 2 * Real.pi * u z₀ := by
          have := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at this
        have hui : IntervalIntegrable (fun θ ↦ u (γ θ)) volume 0 (2 * Real.pi) :=
          (hu.1.comp hγ_cont).intervalIntegrable _ _
        change ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (γ θ) - u z₀) ≤ 0
        rw [intervalIntegral.integral_sub hui intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        linarith
      have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hg_nn θ
      have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 := le_antisymm hint_le hint_nn
      have hsupp : Function.support g ∩ Ioo 0 (2 * Real.pi) = ∅ := by
        by_contra hne_emp
        rw [← Ne, ← Set.nonempty_iff_ne_empty] at hne_emp
        have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
          rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
            (Filter.Eventually.of_forall hg_nn) (hg_cont.intervalIntegrable _ _)]
          refine ⟨Real.two_pi_pos, lt_of_lt_of_le
            ((hg_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume hne_emp)
            (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))⟩
        linarith
      have hg_zero_Ioo : ∀ θ ∈ Ioo 0 (2 * Real.pi), g θ = 0 := by
        intro θ hθ
        by_contra hne0
        have : θ ∈ Function.support g ∩ Ioo 0 (2 * Real.pi) := ⟨hne0, hθ⟩
        rw [hsupp] at this
        exact this
      have hg_zero_Icc : ∀ θ ∈ Icc 0 (2 * Real.pi), g θ = 0 := by
        have hcl : closure (Ioo 0 (2 * Real.pi)) = Icc 0 (2 * Real.pi) :=
          closure_Ioo Real.two_pi_pos.ne
        rw [← hcl]
        exact isClosed_eq hg_cont continuous_const |>.closure_subset_iff.mpr hg_zero_Ioo
      have hw_sphere : (w : ℂ) ∈ sphere (z₁ : ℂ) |r| := by
        rw [mem_sphere_iff_norm, abs_of_pos hr_pos]
      rw [← image_circleMap_Ioc] at hw_sphere
      rcases hw_sphere with ⟨θ, hθ, hθeq⟩
      have hγθ : γ θ = w := UpperHalfPlane.coe_injective hθeq
      have hgθ : g θ = 0 := hg_zero_Icc θ (Ioc_subset_Icc_self hθ)
      linarith [show g θ = u w - u z₀ by simp [g, hγθ]]
  have hcl : closure M ∩ U ⊆ M := by
    rintro z ⟨hzcl, hzU⟩
    refine ⟨hzU, ?_⟩
    have hclosed : IsClosed {w : ℍ | u w = u z₀} := isClosed_eq hu.1 continuous_const
    exact hclosed.closure_subset_iff.mpr (fun w (hw : w ∈ M) ↦ hw.2) hzcl
  exact hU_conn.subset_of_closure_inter_subset hM_open ⟨z₀, hz₀, hz₀, rfl⟩ hcl

/-- **Global strong minimum principle on `ℍ`**: if `u : ℍ → ℝ` satisfies `HasCircleSuperMeanValue`
and attains a global minimum on `ℍ` at `z₀`, then `u` is constant on `ℍ`. -/
theorem eq_const_of_hasCircleSuperMeanValue_of_exists_min {u : ℍ → ℝ}
    (hu : HasCircleSuperMeanValue u) {z₀ : ℍ} (hmin : ∀ z : ℍ, u z₀ ≤ u z) (z : ℍ) :
    u z = u z₀ :=
  eq_const_of_hasCircleSuperMeanValue_of_isMinOn isOpen_univ isPreconnected_univ hu (mem_univ z₀)
    (fun w _ ↦ hmin w) z (mem_univ z)

/-! ### 3. Periodic horodisc barrier theorem -/

private lemma isPreconnected_openStrip (A H : ℝ) :
    IsPreconnected {z : ℍ | A < z.im ∧ z.im < H} := by
  let S : Set ℂ := ({w : ℂ | 0 < w.im} ∩ {w : ℂ | A < w.im}) ∩ {w : ℂ | w.im < H}
  have hS_conv : Convex ℝ S :=
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_gt A)).inter (convex_halfSpace_im_lt H)
  have heq : UpperHalfPlane.coe '' {z : ℍ | A < z.im ∧ z.im < H} = S := by
    ext w
    exact ⟨fun ⟨z, ⟨hz1, hz2⟩, hzw⟩ ↦ ⟨⟨hzw ▸ z.im_pos, hzw ▸ hz1⟩, hzw ▸ hz2⟩,
      fun ⟨⟨hw0, hw1⟩, hw2⟩ ↦ ⟨⟨w, hw0⟩, ⟨hw1, hw2⟩, rfl⟩⟩
  rw [← UpperHalfPlane.isEmbedding_coe.isPreconnected_image, heq]
  exact hS_conv.isPreconnected

private lemma isCompact_horocycleRect {w A H : ℝ} (hA : 0 < A) :
    IsCompact {z : ℍ | (0 ≤ z.re ∧ z.re ≤ w) ∧ A ≤ z.im ∧ z.im ≤ H} := by
  by_cases hwH : 0 ≤ w ∧ A ≤ H
  · let K_C : Set ℂ := (Icc 0 w) ×ℂ (Icc A H)
    have : CompactSpace K_C := isCompact_iff_compactSpace.mp (isCompact_Icc.reProdIm isCompact_Icc)
    let f : K_C → ℍ := fun c ↦ ⟨c.1, hA.trans_le c.2.2.1⟩
    have hf : Continuous f := Continuous.upperHalfPlaneMk continuous_subtype_val _
    have himg : range f = {z : ℍ | (0 ≤ z.re ∧ z.re ≤ w) ∧ A ≤ z.im ∧ z.im ≤ H} := by
      ext z
      exact ⟨fun ⟨⟨_, hc1, hc2⟩, h⟩ ↦ h ▸ ⟨hc1, hc2⟩, fun ⟨hz1, hz2⟩ ↦ ⟨⟨(z : ℂ), hz1, hz2⟩, rfl⟩⟩
    exact himg ▸ isCompact_range hf
  · have hemp : {z : ℍ | (0 ≤ z.re ∧ z.re ≤ w) ∧ A ≤ z.im ∧ z.im ≤ H} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2, hz3⟩ ↦
        hwH ⟨hz1.1.trans hz1.2, hz2.trans hz3⟩
    exact hemp ▸ isCompact_empty

private lemma periodic_zmul_vadd {f : ℍ → ℝ} {w : ℝ} (hf : ∀ z : ℍ, f (w +ᵥ z) = f z)
    (n : ℤ) (z : ℍ) : f (((n : ℝ) * w) +ᵥ z) = f z := by
  induction n with
  | zero => simp
  | succ m ihm =>
    have hadd : ((((m : ℤ) + 1 : ℤ) : ℝ) * w) +ᵥ z = w +ᵥ ((((m : ℤ) : ℝ) * w) +ᵥ z) := by
      ext; push_cast; simp [UpperHalfPlane.coe_vadd]; ring
    rw [hadd, hf, ihm]
  | pred m ihm =>
    let k : ℤ := -(m : ℤ)
    have hsub : (((k - 1 : ℤ) : ℝ) * w) +ᵥ z = (-w) +ᵥ (((k : ℝ) * w) +ᵥ z) := by
      ext; push_cast; simp [UpperHalfPlane.coe_vadd]; ring
    have hw_inv : ∀ τ : ℍ, f ((-w) +ᵥ τ) = f τ := fun τ ↦ by
      simpa [vadd_vadd] using (hf ((-w) +ᵥ τ)).symm
    change f (((k - 1 : ℤ) : ℝ) * w +ᵥ z) = f z
    rw [hsub, hw_inv]
    exact ihm

private lemma floor_vadd_mem_horocycleRect {w A H : ℝ} (hw : 0 < w) {τ : ℍ}
    (hA : A ≤ τ.im) (hH : τ.im ≤ H) :
    ((((-⌊τ.re / w⌋ : ℤ) : ℝ) * w) +ᵥ τ) ∈
      {z : ℍ | (0 ≤ z.re ∧ z.re ≤ w) ∧ A ≤ z.im ∧ z.im ≤ H} := by
  have hre : ((((-⌊τ.re / w⌋ : ℤ) : ℝ) * w) +ᵥ τ).re = τ.re - ⌊τ.re / w⌋ * w := by
    simp [sub_eq_add_neg, add_comm]
  exact ⟨⟨hre ▸ Int.sub_floor_div_mul_nonneg τ.re hw,
    hre ▸ (Int.sub_floor_div_mul_lt τ.re hw).le⟩, by simpa, by simpa⟩

/-- **Periodic horodisc barrier theorem**: if `u : ℍ → ℝ` satisfies `HasCircleSuperMeanValue`, is
bounded below on `ℍ`, and is periodic under horizontal translation by `w > 0`, then for every
height `A > 0` and every `z : ℍ` with `A ≤ z.im`, there exists a point `z'` on the compact
horocycle segment `{z' : ℍ | z'.im = A ∧ 0 ≤ z'.re ∧ z'.re ≤ w}` with `u z' ≤ u z`. -/
theorem le_of_periodic_hasCircleSuperMeanValue_horodisc {u : ℍ → ℝ}
    (hu : HasCircleSuperMeanValue u) (hbdd : ∃ M : ℝ, ∀ z : ℍ, M ≤ u z)
    {w : ℝ} (hw : 0 < w) (hper : ∀ z : ℍ, u (w +ᵥ z) = u z)
    {A : ℝ} (hA : 0 < A) {z : ℍ} (hz : A ≤ z.im) :
    ∃ z' : ℍ, z'.im = A ∧ (0 ≤ z'.re ∧ z'.re ≤ w) ∧ u z' ≤ u z := by
  let Seg : Set ℍ := {z' : ℍ | (0 ≤ z'.re ∧ z'.re ≤ w) ∧ A ≤ z'.im ∧ z'.im ≤ A}
  have hSeg_ne : Seg.Nonempty :=
    ⟨⟨(A : ℂ) * Complex.I, by simp [hA]⟩, ⟨by simp, by simp [hw.le]⟩, by simp, by simp⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (isCompact_horocycleRect hA).exists_isMinOn hSeg_ne hu.1.continuousOn
  have h_im_zmin : z_min.im = A := le_antisymm hz_min_mem.2.2 hz_min_mem.2.1
  refine ⟨z_min, h_im_zmin, hz_min_mem.1, ?_⟩
  rcases hz.eq_or_lt with hzeq | hzlt
  · rw [← periodic_zmul_vadd hper (-⌊z.re / w⌋) z]
    exact isMinOn_iff.mp hz_min _ (floor_vadd_mem_horocycleRect hw hzeq.le hzeq.symm.le)
  · obtain ⟨M, hM⟩ := hbdd
    suffices ∀ ε : ℝ, 0 < ε → u z_min ≤ u z + ε * (z.im - A) by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (u z_min - u z) / (2 * (z.im - A))
      have hle := this ε (div_pos (sub_pos.mpr hlt) (by linarith))
      have hcalc : ε * (z.im - A) = (u z_min - u z) / 2 := by
        simp only [ε]; field_simp [(sub_pos.mpr hzlt).ne']
      linarith
    intro ε hε
    let v : ℍ → ℝ := fun τ ↦ u τ + ε * (τ.im - A)
    have hv_smv : HasCircleSuperMeanValue v := by
      rw [show v = fun τ ↦ u τ + (ε * τ.im + (-(ε * A))) by ext τ; simp [v]; ring]
      exact hu.add ((hasCircleSuperMeanValue_im.smul hε.le).add (hasCircleSuperMeanValue_const _))
    have hv_per : ∀ τ : ℍ, v (w +ᵥ τ) = v τ := fun τ ↦ by simp [v, hper τ]
    let H : ℝ := max z.im (A + (|v z| + |M| + 1) / ε) + 1
    have hH_gt_z : z.im < H := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    let R_box : Set ℍ := {τ : ℍ | (0 ≤ τ.re ∧ τ.re ≤ w) ∧ A ≤ τ.im ∧ τ.im ≤ H}
    have hz₁_box := floor_vadd_mem_horocycleRect hw hz hH_gt_z.le
    obtain ⟨w₀, hw₀_box, hw₀_min⟩ :=
      (isCompact_horocycleRect hA).exists_isMinOn ⟨_, hz₁_box⟩ hv_smv.1.continuousOn
    have hv_w₀_le_z : v w₀ ≤ v z :=
      (isMinOn_iff.mp hw₀_min _ hz₁_box).trans_eq (periodic_zmul_vadd hv_per (-⌊z.re / w⌋) z)
    have hw₀_not_top : w₀.im < H := by
      rcases hw₀_box.2.2.eq_or_lt with htop | hlt_top
      · exfalso
        have h1 : A + (|v z| + |M| + 1) / ε < H :=
          lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        have h3 : |v z| + |M| + 1 < (H - A) * ε := (div_lt_iff₀ hε).mp (by linarith)
        have hv_w₀ : v z < v w₀ := by
          simp only [v, htop]
          linarith [hM w₀, le_abs_self (v z), neg_le_abs M]
        linarith
      · exact hlt_top
    rcases hw₀_box.2.1.eq_or_lt with hbot | hgt_bot
    · have hu_min_le : u z_min ≤ u w₀ := isMinOn_iff.mp hz_min w₀ ⟨hw₀_box.1, hbot.le, hbot.symm.le⟩
      have hv_w₀_eq : v w₀ = u w₀ := by simp [v, ← hbot]
      linarith
    · let Strip : Set ℍ := {τ : ℍ | A < τ.im ∧ τ.im < H}
      have hStrip_open : IsOpen Strip :=
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
          (isOpen_lt UpperHalfPlane.continuous_im continuous_const)
      have hStrip_min : ∀ τ ∈ Strip, v w₀ ≤ v τ := fun τ hτ ↦
        (isMinOn_iff.mp hw₀_min _ (floor_vadd_mem_horocycleRect hw hτ.1.le hτ.2.le)).trans_eq
          (periodic_zmul_vadd hv_per (-⌊τ.re / w⌋) τ)
      have hconst := eq_const_of_hasCircleSuperMeanValue_of_isMinOn hStrip_open
        (isPreconnected_openStrip A H) hv_smv ⟨hgt_bot, hw₀_not_top⟩ hStrip_min
      let δ : ℝ := min ((H - A) / 2) 1
      have hδ_pos : 0 < δ := lt_min (by linarith [hzlt.trans hH_gt_z]) one_pos
      let seq : ℕ → ℍ := fun n ↦
        ⟨(z_min : ℂ) + ((δ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I, by
          simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
          have hpos : 0 < δ * (1 / ((n : ℝ) + 1)) := by positivity
          linarith [z_min.im_pos]⟩
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 z_min) := by
        rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
        have h1 : Filter.Tendsto (fun n : ℕ ↦ δ * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0 : Filter.Tendsto (fun n : ℕ ↦
            ((δ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) Filter.atTop (𝓝 0) := by
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const Complex.I
        simpa [Function.comp_def, seq] using h0.const_add (z_min : ℂ)
      have hseq_strip : ∀ n : ℕ, seq n ∈ Strip := by
        intro n
        have h_im_seq : (seq n).im = A + δ * (1 / ((n : ℝ) + 1)) := by
          rw [← UpperHalfPlane.coe_im]
          simp only [seq, Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, h_im_zmin]
        have hd_pos : 0 < δ * (1 / ((n : ℝ) + 1)) := by positivity
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by linarith)
        have hd_le : δ * (1 / ((n : ℝ) + 1)) ≤ (H - A) / 2 :=
          (mul_le_mul_of_nonneg_left hle1 hδ_pos.le).trans
            ((mul_one δ).le.trans (min_le_left _ _))
        exact ⟨by linarith, by linarith⟩
      have hv_zmin : v z_min = v w₀ :=
        tendsto_nhds_unique (hv_smv.1.continuousAt.tendsto.comp hseq_tendsto)
          (tendsto_const_nhds.congr fun n ↦ (hconst (seq n) (hseq_strip n)).symm)
      have hv_zmin_eq : v z_min = u z_min := by simp [v, h_im_zmin]
      linarith

/-! ### 4. Constancy of bounded-below superharmonic functions for cofinite Fuchsian groups -/

/-- **Cofinite Fuchsian groups have no nonconstant bounded-below superharmonic functions**:
if `Γ ≤ PSL(2, ℝ)` is cofinite and `u : ℍ → ℝ` is a bounded-below `Γ`-invariant superharmonic
function on `ℍ`, then `u` is constant on `ℍ`. -/
theorem eq_const_of_isCofinite_isSuperharmonic {Γ : Subgroup PSL(2, ℝ)} (hΓ : Γ.IsCofinite)
    {u : ℍ → ℝ} (hu : IsSuperharmonicOnUpperHalfPlane u) (hbdd : ∃ M : ℝ, ∀ z : ℍ, M ≤ u z)
    (hinv : ∀ g ∈ Γ, ∀ z : ℍ, u (g • z) = u z) (z w : ℍ) : u z = u w := by
  have := hΓ.discreteTopology
  let p : ℍ := UpperHalfPlane.I
  obtain ⟨n, D, A, hA, hK₀_bdd⟩ := hΓ.exists_isBounded_dirichletDomain_diff_iUnion_horodisc p
  let K₀ : Set ℍ := dirichletDomain Γ p \ ⋃ i : Fin n, (D i).horodisc (A i)
  let seg (i : Fin n) : Set ℍ :=
    (fun x : ℝ ↦ (D i).scaling⁻¹ • (⟨x + A i * Complex.I, by simp [hA i]⟩ : ℍ)) ''
      Icc 0 (D i).width
  let K : Set ℍ := {p} ∪ closure K₀ ∪ ⋃ i : Fin n, seg i
  have hseg_comp : ∀ i : Fin n, IsCompact (seg i) := by
    intro i
    refine isCompact_Icc.image ((continuous_const_smul (D i).scaling⁻¹).comp ?_)
    exact Continuous.upperHalfPlaneMk (by fun_prop) fun x ↦ by simp [hA i]
  have hK_comp : IsCompact K :=
    ((isCompact_singleton.union hK₀_bdd.isCompact_closure).union (isCompact_iUnion hseg_comp))
  obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
    hK_comp.exists_isMinOn ⟨p, Or.inl (Or.inl rfl)⟩ hu.continuous.continuousOn
  have hglobal : ∀ ζ : ℍ, u z₀ ≤ u ζ := by
    intro ζ
    obtain ⟨g, hg⟩ := exists_smul_mem_dirichletDomain (G := Γ) p ζ
    let z₁ : ℍ := (g : PSL(2, ℝ)) • ζ
    have hz₁_dir : z₁ ∈ dirichletDomain Γ p := hg
    have hu_z₁ : u z₁ = u ζ := hinv g g.2 ζ
    rw [← hu_z₁]
    by_cases hhor : z₁ ∈ ⋃ i : Fin n, (D i).horodisc (A i)
    · rcases mem_iUnion.mp hhor with ⟨i, hi⟩
      rw [TauCeti.Subgroup.CuspDatum.mem_horodisc] at hi
      let u_i : ℍ → ℝ := fun τ ↦ u ((D i).scaling⁻¹ • τ)
      have hu_i_smv : HasCircleSuperMeanValue u_i := hu (D i).scaling⁻¹
      have hu_i_bdd : ∃ M : ℝ, ∀ τ : ℍ, M ≤ u_i τ := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M, fun τ ↦ hM _⟩
      have hu_i_per : ∀ τ : ℍ, u_i ((D i).width +ᵥ τ) = u_i τ := by
        intro τ
        have hgen : ((D i).generator : PSL(2, ℝ)) ∈ Γ := (D i).generator.2
        have hcoe := (D i).coe_scaling_smul_generator ((D i).scaling⁻¹ • τ)
        rw [smul_inv_smul] at hcoe
        have hsmul : (D i).scaling • ((D i).generator : PSL(2, ℝ)) • ((D i).scaling⁻¹ • τ) =
            (D i).width +ᵥ τ := by
          apply UpperHalfPlane.coe_injective
          rw [hcoe, UpperHalfPlane.coe_vadd, add_comm]
        have hinv_smul : (D i).scaling⁻¹ • ((D i).width +ᵥ τ) =
            ((D i).generator : PSL(2, ℝ)) • ((D i).scaling⁻¹ • τ) := by
          rw [← hsmul, inv_smul_smul]
        simpa only [u_i, hinv_smul] using hinv _ hgen ((D i).scaling⁻¹ • τ)
      obtain ⟨τ', hτ'_im, hτ'_re, hτ'_le⟩ :=
        le_of_periodic_hasCircleSuperMeanValue_horodisc hu_i_smv hu_i_bdd (D i).width_pos
          hu_i_per (hA i) (z := (D i).scaling • z₁) hi.le
      have hτ'_eq : τ' = ⟨τ'.re + A i * Complex.I, by simp [hA i]⟩ := by
        apply UpperHalfPlane.coe_injective
        simpa [← hτ'_im] using (Complex.re_add_im (τ' : ℂ)).symm
      have hmem_seg : (D i).scaling⁻¹ • τ' ∈ seg i :=
        ⟨τ'.re, hτ'_re, congrArg ((D i).scaling⁻¹ • ·) hτ'_eq.symm⟩
      have hmem_K : (D i).scaling⁻¹ • τ' ∈ K := Or.inr (mem_iUnion.mpr ⟨i, hmem_seg⟩)
      have hz₀_le : u z₀ ≤ u_i τ' := isMinOn_iff.mp hz₀_min _ hmem_K
      have hu_i_z₁ : u_i ((D i).scaling • z₁) = u z₁ := by simp [u_i]
      exact hz₀_le.trans (hτ'_le.trans_eq hu_i_z₁)
    · have hz₁_K : z₁ ∈ K := Or.inl (Or.inr (subset_closure ⟨hz₁_dir, hhor⟩))
      exact isMinOn_iff.mp hz₀_min z₁ hz₁_K
  have hconst := eq_const_of_hasCircleSuperMeanValue_of_exists_min hu.hasCircleSuperMeanValue
    hglobal
  rw [hconst z, hconst w]

end Fuchsian
