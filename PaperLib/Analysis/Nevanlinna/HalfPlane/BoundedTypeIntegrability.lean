module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics
public import PaperLib.Analysis.Nevanlinna.PoissonJensen
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Functions of Bounded Type on Domains and Real-Axis Boundary Integrability

This module defines functions of bounded type on `G ⊆ ℂ` (`ValueDistribution.IsBoundedTypeOn`),
establishes subdomain monotonicity, constant and connected-domain criteria, and exponential
witnesses on the upper half-plane, develops the unit-disc Cayley pullback and Poisson–Jensen
bounds for bounded-type functions, and proves that `t ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)`
is integrable on `ℝ` whenever `f` has bounded type on the open upper half-plane and is
meromorphic on an open neighborhood of `{z : ℂ | 0 ≤ z.im}`.

## Main declarations

* `ValueDistribution.IsBoundedTypeOn`, `ValueDistribution.isBoundedTypeOn_def`,
  `ValueDistribution.isBoundedTypeOn_iff`, `ValueDistribution.IsBoundedTypeOn.mono`,
  `ValueDistribution.isBoundedTypeOn_of_differentiableOn_bddAbove`,
  `ValueDistribution.isBoundedTypeOn_const`,
  `ValueDistribution.isBoundedTypeOn_of_isConnected`,
  `ValueDistribution.isBoundedTypeOn_exp_I_mul_uhp`,
  `ValueDistribution.isBoundedTypeOn_exp_neg_I_mul_uhp`.
* `ValueDistribution.uhpCayleyMap`, `ValueDistribution.uhpCayleyMap_def`,
  `ValueDistribution.uhpCayleyMap_mem_uhp`, `ValueDistribution.uhpCayleyMap_discCoordinate`.
* `ValueDistribution.uhpCharacteristic_connectedComponentIn_I`,
  `ValueDistribution.uhpCharacteristic_eq_zero_of_meromorphicOrderAt_eq_top`,
  `ValueDistribution.exists_radius_Ioo_divisor_eq_zero_ball`,
  `ValueDistribution.exists_bounded_disc_quotient_of_isBoundedTypeOn`,
  `ValueDistribution.jensen_unitBall_bounds`.
* `ValueDistribution.integrable_posLog_norm_div_one_add_sq_of_isBoundedTypeOn`.

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); A. A. Gol'dberg and I. V. Ostrovskii, *Value Distribution of Meromorphic
  Functions*, Chapter I, Section 5 (Property 4).
-/

public section

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open PaperLib.ValueDistribution
open scoped ComplexConjugate Interval

namespace ValueDistribution

/-! ### Section 1: Functions of Bounded Type on Domains -/

section BoundedTypeOn

/-- A function `f : ℂ → ℂ` has bounded type on `G ⊆ ℂ` if it agrees codiscretely on `G` with a
quotient `f₁ / f₂` of bounded holomorphic functions on `G`, where `f₂` does not vanish
identically on any neighborhood within `G`. -/
def IsBoundedTypeOn (f : ℂ → ℂ) (G : Set ℂ) : Prop :=
  ∃ f₁ f₂ : ℂ → ℂ,
    DifferentiableOn ℂ f₁ G ∧ DifferentiableOn ℂ f₂ G ∧
    BddAbove ((fun z ↦ ‖f₁ z‖) '' G) ∧ BddAbove ((fun z ↦ ‖f₂ z‖) '' G) ∧
    (∀ z ∈ G, ∃ᶠ w in 𝓝[G] z, f₂ w ≠ 0) ∧
    f =ᶠ[codiscreteWithin G] fun z ↦ f₁ z / f₂ z

/-- Definitional formula for `ValueDistribution.IsBoundedTypeOn`. -/
theorem isBoundedTypeOn_def (f : ℂ → ℂ) (G : Set ℂ) :
    IsBoundedTypeOn f G ↔
      ∃ f₁ f₂ : ℂ → ℂ,
        DifferentiableOn ℂ f₁ G ∧ DifferentiableOn ℂ f₂ G ∧
        BddAbove ((fun z ↦ ‖f₁ z‖) '' G) ∧ BddAbove ((fun z ↦ ‖f₂ z‖) '' G) ∧
        (∀ z ∈ G, ∃ᶠ w in 𝓝[G] z, f₂ w ≠ 0) ∧
        f =ᶠ[codiscreteWithin G] fun z ↦ f₁ z / f₂ z := Iff.rfl

/-- Simplifier characterization of `ValueDistribution.IsBoundedTypeOn`. -/
@[simp]
theorem isBoundedTypeOn_iff (f : ℂ → ℂ) (G : Set ℂ) :
    IsBoundedTypeOn f G ↔
      ∃ f₁ f₂ : ℂ → ℂ,
        DifferentiableOn ℂ f₁ G ∧ DifferentiableOn ℂ f₂ G ∧
        BddAbove ((fun z ↦ ‖f₁ z‖) '' G) ∧ BddAbove ((fun z ↦ ‖f₂ z‖) '' G) ∧
        (∀ z ∈ G, ∃ᶠ w in 𝓝[G] z, f₂ w ≠ 0) ∧
        f =ᶠ[codiscreteWithin G] fun z ↦ f₁ z / f₂ z := Iff.rfl

/-- Bounded type is monotone with respect to open subdomains `G₁ ⊆ G₂`. -/
theorem IsBoundedTypeOn.mono {f : ℂ → ℂ} {G₁ G₂ : Set ℂ}
    (hf : IsBoundedTypeOn f G₂) (hG₁ : IsOpen G₁) (hsub : G₁ ⊆ G₂) : IsBoundedTypeOn f G₁ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hb₁, hb₂, hfreq, hcod⟩ := hf
  exact ⟨f₁, f₂, hf₁.mono hsub, hf₂.mono hsub, hb₁.mono (Set.image_mono hsub),
    hb₂.mono (Set.image_mono hsub), fun z hz ↦ (hfreq z (hsub hz)).filter_mono
      (nhdsWithin_le_nhds.trans (hG₁.nhdsWithin_eq hz).ge),
    hcod.filter_mono (Filter.codiscreteWithin_mono hsub)⟩

/-- Every bounded holomorphic function on `G` has bounded type on `G`. -/
theorem isBoundedTypeOn_of_differentiableOn_bddAbove {f : ℂ → ℂ} {G : Set ℂ}
    (hf : DifferentiableOn ℂ f G) (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' G)) :
    IsBoundedTypeOn f G :=
  ⟨f, fun _ ↦ 1, hf, differentiableOn_const 1, hbdd, ⟨1, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    fun _ hz ↦ by
      have : Filter.NeBot (𝓝[G] _) := neBot_of_le (pure_le_nhdsWithin hz)
      exact Filter.Frequently.of_forall fun _ ↦ one_ne_zero,
    EventuallyEq.of_eq (funext fun z ↦ (div_one (f z)).symm)⟩

/-- Every constant function has bounded type on any set `G ⊆ ℂ`. -/
theorem isBoundedTypeOn_const (c : ℂ) (G : Set ℂ) : IsBoundedTypeOn (fun _ ↦ c) G :=
  isBoundedTypeOn_of_differentiableOn_bddAbove (differentiableOn_const c)
    ⟨‖c‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩

/-- Criterion for bounded type on a connected open domain `G`: it suffices that `f = f₁ / f₂`
where `f₂ ≠ 0` on `G` for bounded holomorphic `f₁, f₂` with `f₂ z₀ ≠ 0` at one point `z₀ ∈ G`. -/
theorem isBoundedTypeOn_of_isConnected {f f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hGc : IsConnected G)
    (hf₁ : DifferentiableOn ℂ f₁ G) (hf₂ : DifferentiableOn ℂ f₂ G)
    (hb₁ : BddAbove ((fun z ↦ ‖f₁ z‖) '' G)) (hb₂ : BddAbove ((fun z ↦ ‖f₂ z‖) '' G))
    {z₀ : ℂ} (hz₀ : z₀ ∈ G) (hf₂₀ : f₂ z₀ ≠ 0)
    (heq : ∀ z ∈ G, f₂ z ≠ 0 → f z = f₁ z / f₂ z) : IsBoundedTypeOn f G := by
  have hf₂_an := hf₂.analyticOnNhd hGo
  refine ⟨f₁, f₂, hf₁, hf₂, hb₁, hb₂, fun z hz ↦ ?_, ?_⟩
  · by_contra hnot; rw [Filter.not_frequently, hGo.nhdsWithin_eq hz] at hnot
    exact hf₂₀ (hf₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hGc.isPreconnected hz
      (hnot.mono fun _ hw ↦ not_not.mp hw) hz₀)
  · filter_upwards [self_mem_codiscreteWithin G,
      hf₂_an.preimage_zero_mem_codiscreteWithin hf₂₀ hz₀ hGc] with z hzG hz0
    exact heq z hzG hz0

private lemma bddAbove_norm_exp_I_mul_uhp :
    BddAbove ((fun z ↦ ‖Complex.exp (Complex.I * z)‖) '' UpperHalfPlane.upperHalfPlaneSet) :=
  ⟨1, by rintro _ ⟨z, hz, rfl⟩; simpa [Complex.norm_exp] using (show 0 < z.im from hz).le⟩

/-- `z ↦ Complex.exp (Complex.I * z)` has bounded type on the open upper half-plane. -/
theorem isBoundedTypeOn_exp_I_mul_uhp :
    IsBoundedTypeOn (fun z ↦ Complex.exp (Complex.I * z)) UpperHalfPlane.upperHalfPlaneSet :=
  isBoundedTypeOn_of_differentiableOn_bddAbove
    ((differentiable_id.const_mul Complex.I).cexp.differentiableOn) bddAbove_norm_exp_I_mul_uhp

/-- `z ↦ Complex.exp (-Complex.I * z)` has bounded type on the open upper half-plane. -/
theorem isBoundedTypeOn_exp_neg_I_mul_uhp :
    IsBoundedTypeOn (fun z ↦ Complex.exp (-Complex.I * z)) UpperHalfPlane.upperHalfPlaneSet :=
  ⟨fun _ ↦ 1, fun z ↦ Complex.exp (Complex.I * z), differentiableOn_const 1,
    (differentiable_id.const_mul Complex.I).cexp.differentiableOn,
    ⟨1, by rintro _ ⟨_, _, rfl⟩; simp⟩, bddAbove_norm_exp_I_mul_uhp,
    fun _ hz ↦ by
      have : Filter.NeBot (𝓝[UpperHalfPlane.upperHalfPlaneSet] _) :=
        neBot_of_le (pure_le_nhdsWithin hz)
      exact Filter.Frequently.of_forall fun _ ↦ Complex.exp_ne_zero _,
    EventuallyEq.of_eq (funext fun z ↦ by rw [one_div, ← Complex.exp_neg, neg_mul])⟩

end BoundedTypeOn

/-! ### Section 2: Cayley Pullback, Jensen Bounds, and Boundary Integrability -/

section DiscPullbackAndIntegrability

private lemma uhpClosure_subset_cc {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    {z : ℂ | 0 ≤ z.im} ⊆ connectedComponentIn G Complex.I :=
  (convex_halfSpace_im_ge (r := (0 : ℝ))).isPreconnected.subset_connectedComponentIn (by simp) hG

/-- If `{z : ℂ | 0 ≤ z.im} ⊆ G` and `MeromorphicOn f G`, then `uhpCharacteristic` is invariant
when `G` is replaced by the connected component of `Complex.I` in `G`. -/
theorem uhpCharacteristic_connectedComponentIn_I {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (r : ℝ) :
    uhpCharacteristic f (connectedComponentIn G Complex.I) r = uhpCharacteristic f G r := by
  have hG₀ := uhpClosure_subset_cc hG
  have hf₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  have hpm : ∀ w : ℂ, 0 < w.im →
      uhpPoleMult f (connectedComponentIn G Complex.I) w = uhpPoleMult f G w := fun w hw ↦ by
    simp only [uhpPoleMult_def]; rw [divisor_apply hf₀ (hG₀ hw.le), divisor_apply hf (hG hw.le)]
  have hunint : ∀ t, uhpCountingUnint f (connectedComponentIn G Complex.I) t =
      uhpCountingUnint f G t := fun t ↦ by
    simp only [uhpCountingUnint_def]; congr 1; ext w; split_ifs with hc <;> simp [hc, hpm]
  simp only [uhpCharacteristic_def, uhpCounting_def]; simp_rw [hunint]

private lemma isBoundedType_degenerate {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (htop : ∃ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w = ⊤) :
    Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume ∧
      (∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r = 0) := by
  have hG₀_open : IsOpen (connectedComponentIn G Complex.I) := hGo.connectedComponentIn
  have hG₀ := uhpClosure_subset_cc hG
  have hf₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  obtain ⟨w₀, hw₀, hw₀_top⟩ := htop
  have hall_top : ∀ z ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f z = ⊤ :=
    fun z hz ↦ hf₀.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_connectedComponentIn hw₀ hz hw₀_top
  have hF_zero : ∀ z ∈ connectedComponentIn G Complex.I,
      toMeromorphicNFOn f (connectedComponentIn G Complex.I) z = 0 := fun z hz ↦ by
    have hne : meromorphicOrderAt (toMeromorphicNFOn f
        (connectedComponentIn G Complex.I)) z ≠ 0 := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hf₀ hz, hall_top z hz]; exact WithTop.top_ne_coe
    rw [← toMeromorphicNFAt_eq_self.2 (meromorphicNFOn_toMeromorphicNFOn f _ hz)]
    exact toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hne
  obtain ⟨hC_count, _, hC_eq⟩ := exists_countable_toMeromorphicNFOn_eq hG₀_open hG₀ hf₀
  have hS_meas : (volume : Measure ℝ)
      ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' ({z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im})) = 0 :=
    (hC_count.preimage Complex.ofReal_injective).measure_zero _
  have hae0 : (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) =ᵐ[volume] 0 := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS_meas]
      with t ht
    rw [← (hC_eq (t : ℂ) ⟨by simp, ht⟩).1, hF_zero (t : ℂ) (hG₀ (by simp))]; simp
  refine ⟨(integrable_zero ℝ ℝ volume).congr hae0.symm, fun r hr ↦ ?_⟩
  have hu : ∀ t, uhpCountingUnint f (connectedComponentIn G Complex.I) t = 0 := fun t ↦
    finsum_eq_zero_of_forall_eq_zero fun z ↦ by
      split_ifs with hc
      · rw [uhpPoleMult_def, divisor_apply hf₀ (hG₀ hc.1.le), hall_top z (hG₀ hc.1.le)]; simp
      · rfl
  have hcount : uhpCounting (toMeromorphicNFOn f (connectedComponentIn G Complex.I))
      (connectedComponentIn G Complex.I) r = 0 := by
    rw [uhpCounting_toMeromorphicNFOn hf₀ r, uhpCounting_def]; simp [hu]
  have hreal :
      uhpProximityReal (toMeromorphicNFOn f (connectedComponentIn G Complex.I)) r = 0 := by
    rw [uhpProximityReal_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      fun t _ ↦ by rw [hF_zero _ (hG₀ (by simp)), hF_zero _ (hG₀ (by simp))]; simp,
      intervalIntegral.integral_zero, mul_zero]
  have harc : uhpProximityArc (toMeromorphicNFOn f (connectedComponentIn G Complex.I)) r = 0 := by
    rw [uhpProximityArc_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hzim := uhpPolarPt_im_nonneg (zero_le_one.trans hr) hθ
      rw [uhpPolarPt_def] at hzim; rw [hF_zero _ (hG₀ hzim)]; simp,
      intervalIntegral.integral_zero, mul_zero]
  rw [← uhpCharacteristic_connectedComponentIn_I hG hf r,
    ← uhpCharacteristic_toMeromorphicNFOn hG₀_open hG₀ hf₀ (zero_le_one.trans hr),
    uhpCharacteristic_def, hreal, harc, hcount, add_zero, add_zero]

/-- If `f` is meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and has infinite
meromorphic order at some point of the connected component of `Complex.I` in `G`, then
`uhpCharacteristic f G r = 0` for all `1 ≤ r`. -/
theorem uhpCharacteristic_eq_zero_of_meromorphicOrderAt_eq_top {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (htop : ∃ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w = ⊤)
    {r : ℝ} (hr : 1 ≤ r) : uhpCharacteristic f G r = 0 :=
  (isBoundedType_degenerate hGo hG hf htop).2 r hr

private lemma analyticOrderNatAt_eq_zero_of_ne {h₂ : ℂ → ℂ}
    (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1))
    (hntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (ha0 : h₂ a ≠ 0) : analyticOrderNatAt h₂ a = 0 :=
  Nat.cast_eq_zero.mp <| by
    have hnt : analyticOrderAt h₂ a ≠ ⊤ := fun htop ↦
      hntop a ha (by rw [(hh₂ a ha).meromorphicOrderAt_eq, htop]; rfl)
    rw [Nat.cast_analyticOrderNatAt hnt, (hh₂ a ha).analyticOrderAt_eq_zero.mpr ha0]

private lemma posLog_quot_le {x y : ℂ} {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) :
    Real.posLog ‖x / y‖ ≤ Real.log M + Real.posLog ‖y‖⁻¹ := by
  rw [norm_div, div_eq_mul_inv]
  have h1 := Real.posLog_mul (x := ‖x‖) (y := ‖y‖⁻¹)
  have h2 : Real.posLog ‖x‖ ≤ Real.log M :=
    (Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _)) hx).trans_eq
      (Real.posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hM)]; exact hM))
  linarith

/-- Inverse Cayley map `(z₀ - conj z₀ * w) / (1 - w)` sending the open unit disc onto the open
upper half-plane with `0 ↦ z₀`. -/
noncomputable def uhpCayleyMap (z₀ : UpperHalfPlane) (w : ℂ) : ℂ :=
  ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * w) / (1 - w)

/-- Definitional formula for `ValueDistribution.uhpCayleyMap`. -/
theorem uhpCayleyMap_def (z₀ : UpperHalfPlane) (w : ℂ) :
    uhpCayleyMap z₀ w = ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * w) / (1 - w) := by
  rw [uhpCayleyMap]

/-- `uhpCayleyMap z₀` maps the open unit ball `Metric.ball 0 1` into
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpCayleyMap_mem_uhp {z₀ : UpperHalfPlane} {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    uhpCayleyMap z₀ w ∈ UpperHalfPlane.upperHalfPlaneSet := by
  let wd := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
  rw [show uhpCayleyMap z₀ w = ((UpperHalfPlane.discCoordinateHomeomorph z₀).symm wd : ℂ) from
    (UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z₀ wd).symm]
  exact ((UpperHalfPlane.discCoordinateHomeomorph z₀).symm wd).im_pos

/-- `uhpCayleyMap z₀` is left inverse to `UpperHalfPlane.discCoordinate z₀` on
`UpperHalfPlane`. -/
theorem uhpCayleyMap_discCoordinate (z₀ p : UpperHalfPlane) :
    uhpCayleyMap z₀ (UpperHalfPlane.discCoordinate z₀ p) = p := by
  let wd := Complex.UnitDisc.mk _ (UpperHalfPlane.norm_discCoordinate_lt_one z₀ p)
  rw [show uhpCayleyMap z₀ (UpperHalfPlane.discCoordinate z₀ p) =
      ((UpperHalfPlane.discCoordinateHomeomorph z₀).symm wd : ℂ) from
    (UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z₀ wd).symm]
  exact congrArg (fun q : UpperHalfPlane ↦ (q : ℂ)) (UpperHalfPlane.discCoordinate_injective z₀
    (UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z₀ wd))

/-- Every open radial subinterval `(r₁, r₂)` with `r₁ < r₂ < 1` contains a radius `R` on whose
circle an analytic function `g` on `Metric.ball 0 1` (with `meromorphicOrderAt g ≠ ⊤`) has
trivial divisor on `Metric.closedBall 0 R` and does not vanish. -/
theorem exists_radius_Ioo_divisor_eq_zero_ball {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt g w ≠ ⊤)
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1) :
    ∃ R ∈ Set.Ioo r₁ r₂, ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      MeromorphicOn.divisor g (Metric.closedBall 0 R) ζ = 0 ∧ g ζ ≠ 0 := by
  have hcb_sub : Metric.closedBall (0 : ℂ) r₂ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hr₂
  let D := MeromorphicOn.divisor g (Metric.closedBall 0 r₂)
  obtain ⟨R, hR_Ioo, hR_notMem⟩ := ((Set.Ioo_infinite hr₁₂).sdiff
    ((D.finiteSupport (isCompact_closedBall 0 r₂)).image (fun z : ℂ ↦ ‖z‖))).nonempty
  have hgR := hg.mono ((Metric.closedBall_subset_closedBall hR_Ioo.2.le).trans hcb_sub)
  refine ⟨R, hR_Ioo, fun ζ hζ ↦ ?_⟩
  have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  have hζ_cbR : ζ ∈ Metric.closedBall (0 : ℂ) R := Metric.sphere_subset_closedBall hζ
  have hζ_cbr₂ := Metric.closedBall_subset_closedBall hR_Ioo.2.le hζ_cbR
  have hDz : D ζ = 0 := by_contra fun hne ↦ hR_notMem ⟨ζ, hne, hζ_norm⟩
  have hDR : MeromorphicOn.divisor g (Metric.closedBall 0 R) ζ = 0 := by
    rw [MeromorphicOn.divisor_apply hgR.meromorphicOn hζ_cbR]
    rwa [MeromorphicOn.divisor_apply (hg.mono hcb_sub).meromorphicOn hζ_cbr₂] at hDz
  refine ⟨hDR, fun hg0 ↦ ?_⟩
  have hord0 : (meromorphicOrderAt g ζ).untop₀ = 0 := by
    rw [← MeromorphicOn.divisor_apply hgR.meromorphicOn hζ_cbR, hDR]
  lift meromorphicOrderAt g ζ to ℤ using hntop ζ (hcb_sub hζ_cbr₂) with m hm
  have hm0 : m = 0 := by rw [WithTop.untop₀_coe] at hord0; exact hord0
  exact ((hg ζ (hcb_sub hζ_cbr₂)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
    (by rw [← hm, hm0]; rfl)) hg0

private lemma exists_seq_radii_tendsto_one {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt g w ≠ ⊤) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ R : ℕ → ℝ, (∀ n : ℕ, R n ∈ Set.Ioo (max r₀ (1 - 1 / ((n : ℝ) + 2))) 1) ∧
      Tendsto R atTop (𝓝 1) ∧
      (∀ n : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (R n),
        MeromorphicOn.divisor g (Metric.closedBall 0 (R n)) ζ = 0 ∧ g ζ ≠ 0) := by
  have h_ex : ∀ n : ℕ, ∃ R ∈ Set.Ioo (max r₀ (1 - 1 / ((n : ℝ) + 2))) 1,
      ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        MeromorphicOn.divisor g (Metric.closedBall 0 R) ζ = 0 ∧ g ζ ≠ 0 := fun n ↦ by
    let a_n := max r₀ (1 - 1 / ((n : ℝ) + 2))
    have ha : a_n < 1 := max_lt hr₀ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
    obtain ⟨R, hR, hs⟩ := exists_radius_Ioo_divisor_eq_zero_ball hg hntop
      (r₁ := a_n) (r₂ := (a_n + 1) / 2) (by linarith) (by linarith)
    exact ⟨R, ⟨hR.1, hR.2.trans (by linarith)⟩, hs⟩
  choose R hR_Ioo hR_sph using h_ex
  have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp [Function.comp_def]; push_cast; ring
    simpa using tendsto_const_nhds.sub hinv
  exact ⟨R, hR_Ioo, tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
    (fun n ↦ (le_max_right _ _).trans (hR_Ioo n).1.le) (fun n ↦ (hR_Ioo n).2.le), hR_sph⟩

private lemma cayley_exp_I_eq_cot (z₀ : UpperHalfPlane) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 ∧
      uhpCayleyMap z₀ (Complex.exp ((φ : ℂ) * Complex.I)) =
        (((z₀ : ℂ).re - (z₀ : ℂ).im * Real.cot (φ / 2) : ℝ) : ℂ) := by
  have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi (half_pos hφ.1) (by linarith [hφ.2])).ne'
  have hexp_ne : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := fun heq ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
    have hre : φ = (n : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using congrArg (fun w : ℂ ↦ (w / Complex.I).re) hn
    have hn0 : (0 : ℤ) < n := by
      by_contra hle; push Not at hle
      linarith [hφ.1, hre, mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle)
        Real.two_pi_pos.le]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
    linarith [hφ.2, hre, le_mul_of_one_le_left Real.two_pi_pos.le hn1]
  refine ⟨hexp_ne, ?_⟩
  rw [uhpCayleyMap, div_eq_iff (sub_ne_zero.mpr hexp_ne.symm)]
  have hcos_add := Real.cos_add (φ / 2) (φ / 2); have hsin_add := Real.sin_add (φ / 2) (φ / 2)
  rw [add_halves] at hcos_add hsin_add
  have hcos1 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    linarith [hcos_add, Real.cos_sq_add_sin_sq (φ / 2)]
  have hsin2 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by linarith [hsin_add]
  have hcs := Real.cos_sq_add_sin_sq (φ / 2)
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cot_eq_cos_div_sin, hcos1, hsin2]
  · field_simp [hsin_ne]; ring
  · field_simp [hsin_ne]; linear_combination -2 * (z₀ : ℂ).im * Real.sin (φ / 2) * hcs

private lemma cayley_cot_jacobian_props (z₀ : UpperHalfPlane) :
    let ψ : ℝ → ℝ := fun φ ↦ (z₀ : ℂ).re - (z₀ : ℂ).im * Real.cot (φ / 2)
    let ψ' : ℝ → ℝ := fun φ ↦ (z₀ : ℂ).im / (2 * Real.sin (φ / 2) ^ 2)
    let Cz : ℝ := 2 + 2 * (z₀ : ℂ).re ^ 2 + (z₀ : ℂ).im ^ 2
    (∀ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt ψ (ψ' φ) φ) ∧
      Set.InjOn ψ (Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
      ψ '' Set.Ioo (0 : ℝ) (2 * Real.pi) = Set.univ ∧
      (∀ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        0 < ψ' φ ∧ |ψ' φ| / (1 + ψ φ ^ 2) ≤ Cz / (2 * (z₀ : ℂ).im)) := by
  intro ψ ψ' Cz
  have him_pos := z₀.im_pos
  have hd : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt ψ (ψ' φ) φ := fun φ hφ ↦ by
    have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi (half_pos hφ.1) (by linarith [hφ.2])).ne'
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (x / 2)) (-Real.sin (φ / 2) * (1 / 2)) φ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' φ).div_const 2).cos
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2)) (Real.cos (φ / 2) * (1 / 2)) φ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' φ).div_const 2).sin
    have hcot : HasDerivAt (fun x : ℝ ↦ Real.cot (x / 2))
        (-(1 / (2 * Real.sin (φ / 2) ^ 2))) φ := by
      rw [show (fun x : ℝ ↦ Real.cot (x / 2)) = fun x ↦ Real.cos (x / 2) / Real.sin (x / 2) from
        funext fun x ↦ Real.cot_eq_cos_div_sin (x / 2)]
      refine (hcos.div hsin hsin_ne).congr_deriv ?_
      have := Real.cos_sq_add_sin_sq (φ / 2); field_simp [hsin_ne]; nlinarith
    exact ((hasDerivAt_const φ (z₀ : ℂ).re).sub (hcot.const_mul (z₀ : ℂ).im)).congr_deriv
      (by ring)
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    (strictMonoOn_of_deriv_pos (convex_Ioo 0 (2 * Real.pi))
      (fun φ hφ ↦ (hd φ hφ).continuousAt.continuousWithinAt) fun φ hφ ↦ by
        rw [isOpen_Ioo.interior_eq] at hφ; rw [(hd φ hφ).deriv]
        exact div_pos him_pos (mul_pos (by norm_num)
          (pow_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hφ.1) (by linarith [hφ.2])) 2))).injOn
  have himg : ψ '' Set.Ioo (0 : ℝ) (2 * Real.pi) = Set.univ := by
    ext t; simp only [Set.mem_image, Set.mem_univ, iff_true]
    let q := ((z₀ : ℂ).re - t) / (z₀ : ℂ).im
    refine ⟨2 * (Real.pi / 2 - Real.arctan q), ⟨by linarith [Real.arctan_lt_pi_div_two q],
      by linarith [Real.neg_pi_div_two_lt_arctan q]⟩, ?_⟩
    dsimp only [ψ]
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    dsimp only [q]; field_simp [him_pos.ne']; ring
  refine ⟨hd, hinj, himg, fun φ hφ ↦ ?_⟩
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (half_pos hφ.1) (by linarith [hφ.2])
  have hψ'_pos : 0 < ψ' φ := div_pos him_pos (mul_pos (by norm_num) (pow_pos hsin_pos 2))
  have hnorm_sq : ‖((ψ φ : ℝ) : ℂ) - (z₀ : ℂ)‖ ^ 2 = (z₀ : ℂ).im ^ 2 / Real.sin (φ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, ψ,
      Real.cot_eq_cos_div_sin]
    have := Real.cos_sq_add_sin_sq (φ / 2); field_simp [hsin_pos.ne']; nlinarith
  have hnorm_le : ‖((ψ φ : ℝ) : ℂ) - (z₀ : ℂ)‖ ^ 2 ≤ Cz * (1 + ψ φ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, Cz]
    nlinarith [sq_nonneg (ψ φ + (z₀ : ℂ).re), sq_nonneg ((z₀ : ℂ).re * ψ φ),
      sq_nonneg ((z₀ : ℂ).im * ψ φ)]
  have hnorm_pos : 0 < ‖((ψ φ : ℝ) : ℂ) - (z₀ : ℂ)‖ ^ 2 :=
    hnorm_sq ▸ div_pos (sq_pos_of_pos him_pos) (pow_pos hsin_pos 2)
  have hjac_eq : |ψ' φ| / ‖((ψ φ : ℝ) : ℂ) - (z₀ : ℂ)‖ ^ 2 = 1 / (2 * (z₀ : ℂ).im) := by
    rw [abs_of_pos hψ'_pos, hnorm_sq]; dsimp only [ψ']; field_simp [hsin_pos.ne', him_pos.ne']
  refine ⟨hψ'_pos, ?_⟩
  calc |ψ' φ| / (1 + ψ φ ^ 2) ≤ Cz * (|ψ' φ| / ‖((ψ φ : ℝ) : ℂ) - (z₀ : ℂ)‖ ^ 2) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hnorm_pos]
        linarith [mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg (ψ' φ))]
    _ = Cz / (2 * (z₀ : ℂ).im) := by rw [hjac_eq]; ring

/-- Pullback of a nondegenerate function `f` meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}` and of
bounded type on the open upper half-plane to a bounded holomorphic quotient `h₁ / h₂` on
`Metric.ball 0 1` via `uhpCayleyMap z₀`, with `h₂ 0 ≠ 0` and pole multiplicities dominated by
`analyticOrderNatAt h₂`. -/
theorem exists_bounded_disc_quotient_of_isBoundedTypeOn {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (hntop : ∀ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w ≠ ⊤)
    (hbt : IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet) :
    let G₀ := connectedComponentIn G Complex.I; let F := toMeromorphicNFOn f G₀
    ∃ (z₀ : UpperHalfPlane) (M₁ M₂ : ℝ) (h₁ h₂ : ℂ → ℂ),
      1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      AnalyticOnNhd ℂ h₁ (Metric.ball 0 1) ∧ AnalyticOnNhd ℂ h₂ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h₁ w‖ ≤ M₁) ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h₂ w‖ ≤ M₂) ∧
      h₂ 0 ≠ 0 ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, h₂ w ≠ 0 → F (uhpCayleyMap z₀ w) = h₁ w / h₂ w) ∧
      (∀ p : UpperHalfPlane,
        uhpPoleMult F G₀ (p : ℂ) ≤
          analyticOrderNatAt h₂ (UpperHalfPlane.discCoordinate z₀ p)) := by
  intro G₀ F
  have hG₀ := uhpClosure_subset_cc hG
  have hf₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  have hUHP_sub : UpperHalfPlane.upperHalfPlaneSet ⊆ G₀ :=
    fun z hz ↦ hG₀ (show (0 : ℝ) < z.im from hz).le
  have hUHP_conn : IsConnected UpperHalfPlane.upperHalfPlaneSet :=
    ⟨⟨Complex.I, by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hnhds_cod : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      𝓝[≠] z ≤ codiscreteWithin UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
    have hne : 𝓝[≠] z = 𝓝[UpperHalfPlane.upperHalfPlaneSet \ {z}] z := by
      rw [Set.sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)), Set.compl_singleton_eq]
    exact hne ▸ nhdsWithin_le_codiscreteWithin hz
  obtain ⟨f₁, f₂, hf₁, hf₂, hb₁, hb₂, hfreq, hcod⟩ := hbt
  obtain ⟨B₁, hB₁⟩ := bddAbove_def.mp hb₁; obtain ⟨B₂, hB₂⟩ := bddAbove_def.mp hb₂
  have hf₁_an := hf₁.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hf₂_an := hf₂.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  obtain ⟨w₀, hw₀_ne, hw₀_uhp⟩ :=
    ((hfreq Complex.I (by simp)).and_eventually self_mem_nhdsWithin).exists
  have hf₂_cod := hf₂_an.preimage_zero_mem_codiscreteWithin hw₀_ne hw₀_uhp hUHP_conn
  have hF_nf := meromorphicNFOn_toMeromorphicNFOn f G₀
  have hF_cod : F =ᶠ[codiscreteWithin UpperHalfPlane.upperHalfPlaneSet] f :=
    (toMeromorphicNFOn_eqOn_codiscrete hf₀).symm.filter_mono
      (Filter.codiscreteWithin_mono hUHP_sub)
  obtain ⟨z₀_c, hz₀_mem, hz₀_f2⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp))).and
    (hnhds_cod Complex.I (by simp) hf₂_cod)).exists
  let z₀ : UpperHalfPlane := ⟨z₀_c, hz₀_mem⟩
  let h₁ : ℂ → ℂ := f₁ ∘ uhpCayleyMap z₀; let h₂ : ℂ → ℂ := f₂ ∘ uhpCayleyMap z₀
  have hσ_an : AnalyticOnNhd ℂ (uhpCayleyMap z₀) (Metric.ball 0 1) :=
    UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm z₀
  have hh₁_an : AnalyticOnNhd ℂ h₁ (Metric.ball 0 1) :=
    fun w hw ↦ (hf₁_an _ (uhpCayleyMap_mem_uhp hw)).comp (hσ_an w hw)
  have hh₂_an : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1) :=
    fun w hw ↦ (hf₂_an _ (uhpCayleyMap_mem_uhp hw)).comp (hσ_an w hw)
  have hh₂_0 : h₂ 0 ≠ 0 := by simpa [h₂, uhpCayleyMap, z₀] using hz₀_f2
  have hh₂_ntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤ := fun w hw htop ↦ by
    have hev_ne : h₂ =ᶠ[𝓝[≠] w] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hw0 := tendsto_nhds_unique ((hh₂_an w hw).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hev_ne.symm)
    have hev : h₂ =ᶠ[𝓝 w] 0 := by
      rw [Filter.EventuallyEq, ← nhdsNE_sup_pure, Filter.eventually_sup]; exact ⟨hev_ne, hw0⟩
    exact hh₂_0 (hh₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected hw hev (by simp))
  refine ⟨z₀, max 1 B₁, max 1 B₂, h₁, h₂, le_max_left _ _, le_max_left _ _, hh₁_an, hh₂_an,
    fun w hw ↦ (hB₁ _ ⟨_, uhpCayleyMap_mem_uhp hw, rfl⟩).trans (le_max_right _ _),
    fun w hw ↦ (hB₂ _ ⟨_, uhpCayleyMap_mem_uhp hw, rfl⟩).trans (le_max_right _ _),
    hh₂_0, hh₂_ntop, fun w hw h₂w ↦ ?_, fun p ↦ ?_⟩
  · let z := uhpCayleyMap z₀ w; have hz := uhpCayleyMap_mem_uhp (z₀ := z₀) hw
    have hFz : F =ᶠ[𝓝[≠] z] fun u ↦ f₁ u / f₂ u :=
      (hF_cod.trans hcod).filter_mono (hnhds_cod z hz)
    have hquot := (hf₁_an z hz).div (hf₂_an z hz) h₂w
    have hF_an : AnalyticAt ℂ F z :=
      (hF_nf (hUHP_sub hz)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (by rw [meromorphicOrderAt_congr hFz]; exact hquot.meromorphicOrderAt_nonneg)
    exact tendsto_nhds_unique (hF_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hquot.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hFz.symm)
  · by_cases hm0 : uhpPoleMult F G₀ (p : ℂ) = 0
    · rw [hm0]; exact Nat.zero_le _
    · set m := uhpPoleMult F G₀ (p : ℂ); let w := UpperHalfPlane.discCoordinate z₀ p
      have hw : w ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (UpperHalfPlane.norm_discCoordinate_lt_one z₀ p)
      have hσw : uhpCayleyMap z₀ w = p := uhpCayleyMap_discCoordinate z₀ p
      have hFz_ntop : meromorphicOrderAt F (p : ℂ) ≠ ⊤ := by
        rw [meromorphicOrderAt_toMeromorphicNFOn hf₀ (hG₀ p.im_pos.le)]
        exact hntop (p : ℂ) (hG₀ p.im_pos.le)
      lift meromorphicOrderAt F (p : ℂ) to ℤ using hFz_ntop with d hd
      have hdiv : divisor F G₀ (p : ℂ) = d := by
        rw [divisor_apply hF_nf.meromorphicOn (hG₀ p.im_pos.le), ← hd, WithTop.untop₀_coe]
      have hm_eq : d = -(m : ℤ) := by
        dsimp only [m] at hm0 ⊢; rw [uhpPoleMult_def, hdiv] at hm0 ⊢; omega
      obtain ⟨g, hg_an, hgz, hF_eq⟩ := (meromorphicOrderAt_eq_int_iff
        (hF_nf.meromorphicOn (p : ℂ) (hG₀ p.im_pos.le))).mp (by rw [← hd, hm_eq])
      have hle_z := hnhds_cod (p : ℂ) p.im_pos
      have hfg_ne : (fun u ↦ f₂ u * g u) =ᶠ[𝓝[≠] (p : ℂ)] fun u ↦ (u - p) ^ m * f₁ u := by
        filter_upwards [hF_eq, (hF_cod.trans hcod).filter_mono hle_z, hle_z hf₂_cod,
          self_mem_nhdsWithin] with u huF huf hu2 hne
        have huz := sub_ne_zero.mpr hne; have hu2' : f₂ u ≠ 0 := hu2
        dsimp only [F, G₀] at huf; rw [huF, smul_eq_mul, zpow_neg, zpow_natCast] at huf
        calc f₂ u * g u = (u - p) ^ m * (f₂ u * (((u - p) ^ m)⁻¹ * g u)) := by
              field_simp [pow_ne_zero m huz]
          _ = (u - p) ^ m * f₁ u := by rw [huf, mul_div_cancel₀ _ hu2']
      have hval_z := tendsto_nhds_unique (((hf₂_an (p : ℂ) p.im_pos).continuousAt.mul
        hg_an.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
        (((((continuousAt_id.sub continuousAt_const).pow m).mul
          (hf₁_an (p : ℂ) p.im_pos).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds).congr' hfg_ne.symm)
      have hfg_z : (fun u ↦ f₂ u * g u) =ᶠ[𝓝 (p : ℂ)] fun u ↦ (u - p) ^ m * f₁ u := by
        rw [Filter.EventuallyEq, ← nhdsNE_sup_pure, Filter.eventually_sup]; exact ⟨hfg_ne, hval_z⟩
      have hpull : (fun u ↦ h₂ u * g (uhpCayleyMap z₀ u)) =ᶠ[𝓝 w]
          fun u ↦ (uhpCayleyMap z₀ u - uhpCayleyMap z₀ w) ^ m * h₁ u := by
        rw [← hσw] at hfg_z
        exact ((hσ_an w hw).continuousAt.tendsto.eventually hfg_z).mono fun _ hu ↦ hu
      have h1w : (1 : ℂ) - w ≠ 0 := fun h0 ↦ by
        have hnw : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        linarith [mem_ball_zero_iff.mp hw]
      let k : ℂ → ℂ := fun u ↦ ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / ((1 - u) * (1 - w))
      have hfac_w : (fun u ↦ h₂ u * g (uhpCayleyMap z₀ u)) =ᶠ[𝓝 w]
          fun u ↦ (u - w) ^ m * (k u ^ m * h₁ u) := by
        filter_upwards [hpull, Metric.isOpen_ball.mem_nhds hw] with u hu hu_ball
        have h1u : (1 : ℂ) - u ≠ 0 := fun h0 ↦ by
          have hnu : ‖u‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
          linarith [mem_ball_zero_iff.mp hu_ball]
        have hsub : uhpCayleyMap z₀ u - uhpCayleyMap z₀ w = (u - w) * k u := by
          dsimp only [uhpCayleyMap, k]; field_simp [h1u, h1w]; ring
        rw [hu, hsub, mul_pow, mul_assoc]
      have hgσ_an : AnalyticAt ℂ (fun u ↦ g (uhpCayleyMap z₀ u)) w :=
        (hσw ▸ hg_an).comp (hσ_an w hw)
      have hk_an : AnalyticAt ℂ k w :=
        analyticAt_const.div ((analyticAt_const.sub analyticAt_id).mul analyticAt_const)
          (mul_ne_zero h1w h1w)
      have hord_L :
          analyticOrderAt (fun u ↦ h₂ u * g (uhpCayleyMap z₀ u)) w = analyticOrderAt h₂ w := by
        change analyticOrderAt (h₂ * fun u ↦ g (uhpCayleyMap z₀ u)) w = analyticOrderAt h₂ w
        rw [analyticOrderAt_mul (hh₂_an w hw) hgσ_an,
          hgσ_an.analyticOrderAt_eq_zero.mpr (by simpa [hσw] using hgz), add_zero]
      have hord_R :
          (m : ℕ∞) ≤ analyticOrderAt (fun u ↦ (u - w) ^ m * (k u ^ m * h₁ u)) w := by
        have hsub_an : AnalyticAt ℂ (fun u : ℂ ↦ u - w) w := analyticAt_id.sub analyticAt_const
        change (m : ℕ∞) ≤ analyticOrderAt ((fun u ↦ u - w) ^ m * (k ^ m * h₁)) w
        rw [analyticOrderAt_mul (hsub_an.pow m) ((hk_an.pow m).mul (hh₁_an w hw)),
          analyticOrderAt_pow hsub_an, analyticOrderAt_id_sub_const_self, nsmul_eq_mul, mul_one]
        exact le_self_add
      have h_le : (m : ℕ∞) ≤ analyticOrderAt h₂ w :=
        hord_L ▸ (analyticOrderAt_congr hfac_w) ▸ hord_R
      have hh₂_nt : analyticOrderAt h₂ w ≠ ⊤ := fun htop ↦
        hh₂_ntop w hw (by rw [(hh₂_an w hw).meromorphicOrderAt_eq, htop]; rfl)
      rw [← Nat.cast_analyticOrderNatAt hh₂_nt] at h_le; exact Nat.cast_le.mp h_le

/-- Poisson–Jensen unit-disc estimates for a bounded analytic function `h₂` on `Metric.ball 0 1`
with `h₂ 0 ≠ 0`: on every divisor-avoiding sphere `Metric.sphere 0 R`, `circleAverage` of
`posLog ‖h₂ ·‖⁻¹`, the Jensen zero-sum, and the interior bound on `posLog ‖h₂ w‖⁻¹` are
controlled by `K₂ = Real.log M₂ - Real.log ‖h₂ 0‖`, and the full unit-ball sum over any
finite subset `S ⊆ Metric.ball 0 1` satisfies `∑ a ∈ S, ord_a(h₂) * log (1 / ‖a‖) ≤ K₂`. -/
theorem jensen_unitBall_bounds {h₂ : ℂ → ℂ} {M₂ : ℝ}
    (hM₂ : 1 ≤ M₂) (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1))
    (hbdd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h₂ w‖ ≤ M₂)
    (h0 : h₂ 0 ≠ 0) (hntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤) :
    let K₂ : ℝ := Real.log M₂ - Real.log ‖h₂ 0‖
    0 ≤ K₂ ∧
      (∀ {R : ℝ}, R ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ ζ ∈ Metric.sphere (0 : ℂ) R,
          MeromorphicOn.divisor h₂ (Metric.closedBall 0 R) ζ = 0 ∧ h₂ ζ ≠ 0) →
        circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 R ≤ K₂ ∧
        (∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
          (analyticOrderNatAt h₂ a : ℝ) * Real.log (R / ‖a‖)) ≤ K₂ ∧
        (∀ w ∈ Metric.ball (0 : ℂ) R, h₂ w ≠ 0 →
          Real.posLog ‖h₂ w‖⁻¹ ≤ (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ +
            ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
              (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖))) ∧
      (∀ S : Finset ℂ, (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 →
        (∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖)) ≤ K₂) := by
  intro K₂; classical
  have hK₂_nn : 0 ≤ K₂ :=
    sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr h0) (hbdd 0 (by simp)))
  have hR_prop : ∀ {R : ℝ}, R ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        MeromorphicOn.divisor h₂ (Metric.closedBall 0 R) ζ = 0 ∧ h₂ ζ ≠ 0) →
      circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 R ≤ K₂ ∧
      (∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
        (analyticOrderNatAt h₂ a : ℝ) * Real.log (R / ‖a‖)) ≤ K₂ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, h₂ w ≠ 0 →
        Real.posLog ‖h₂ w‖⁻¹ ≤ (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ +
          ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
            (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖)) := by
    intro R hR hsph
    have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hR.2
    have hh₂_cb := hh₂.mono hcb_sub
    have hntop_cb : ∀ u ∈ Metric.closedBall (0 : ℂ) R, meromorphicOrderAt h₂ u ≠ ⊤ :=
      fun u hu ↦ hntop u (hcb_sub hu)
    have hdiv_eq : ∀ a ∈ Metric.ball (0 : ℂ) R,
        (MeromorphicOn.divisor h₂ (Metric.closedBall 0 R) a : ℝ) =
          (analyticOrderNatAt h₂ a : ℝ) := fun a ha ↦ by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hh₂_cb.meromorphicOn
        (hh₂ a (hcb_sub (Metric.ball_subset_closedBall ha))) (Metric.ball_subset_closedBall ha)]
      norm_cast
    have hcont_pos : ContinuousOn (fun ζ ↦ Real.posLog ‖h₂ ζ‖) (Metric.sphere (0 : ℂ) |R|) := by
      rw [abs_of_pos hR.1]
      exact Real.continuous_posLog.comp_continuousOn
        ((hh₂_cb.mono Metric.sphere_subset_closedBall).continuousOn.norm)
    have hcont_inv :
        ContinuousOn (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) (Metric.sphere (0 : ℂ) |R|) := by
      rw [abs_of_pos hR.1]
      exact Real.continuous_posLog.comp_continuousOn ((hh₂_cb.mono
        Metric.sphere_subset_closedBall).continuousOn.norm.inv₀ fun ζ hζ ↦
        norm_ne_zero_iff.mpr (hsph ζ hζ).2)
    have hcont_log : ContinuousOn (fun ζ ↦ Real.log ‖h₂ ζ‖) (Metric.sphere (0 : ℂ) |R|) := by
      rw [abs_of_pos hR.1]
      exact (hh₂_cb.mono Metric.sphere_subset_closedBall).continuousOn.norm.log
        fun ζ hζ ↦ norm_ne_zero_iff.mpr (hsph ζ hζ).2
    have hpj0 := poisson_jensen_formula hR.1 hh₂_cb.meromorphicOn hntop_cb
      (fun ζ hζ ↦ (hsph ζ hζ).1) (Metric.mem_ball_self hR.1) (hh₂ 0 (by simp)) h0
    have hp_eq : TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖h₂ ζ‖) 0 R 0 =
        circleAverage (fun ζ ↦ Real.log ‖h₂ ζ‖) 0 R := by
      rw [TauCeti.planarPoissonIntegral_def]; refine circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_of_pos hR.1, Metric.mem_sphere, dist_zero_right] at hζ
      change poissonKernel 0 0 ζ * Real.log ‖h₂ ζ‖ = Real.log ‖h₂ ζ‖
      simp only [poissonKernel_def, sub_zero, norm_zero, zero_pow two_ne_zero, hζ,
        div_self (pow_ne_zero 2 hR.1.ne'), one_mul]
    have hlog_ca : circleAverage (fun ζ ↦ Real.log ‖h₂ ζ‖) 0 R =
        circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖) 0 R -
          circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 R := by
      rw [← circleAverage_sub hcont_pos.circleIntegrable' hcont_inv.circleIntegrable']
      exact circleAverage_congr_sphere fun ζ _ ↦ (Real.posLog_sub_posLog_inv (x := ‖h₂ ζ‖)).symm
    have hca_pos_le : circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖) 0 R ≤ Real.log M₂ :=
      circleAverage_mono_on_of_le_circle hcont_pos.circleIntegrable' fun ζ hζ ↦ by
        rw [abs_of_pos hR.1] at hζ
        exact (Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _))
          (hbdd ζ (hcb_sub (Metric.sphere_subset_closedBall hζ)))).trans_eq
          (Real.posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hM₂)]; exact hM₂))
    have hsum0_eq :
        (∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
          (MeromorphicOn.divisor h₂ (Metric.closedBall 0 R) a : ℝ) *
            Real.log ‖blaschkeFactor R a 0‖) =
          -(∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
            (analyticOrderNatAt h₂ a : ℝ) * Real.log (R / ‖a‖)) := by
      rw [← finsum_neg_distrib]; refine finsum_congr fun a ↦ ?_
      by_cases ha : a ∈ Metric.ball (0 : ℂ) R
      · simp only [ha, finsum_true, hdiv_eq a ha]
        by_cases ha0 : a = 0
        · subst ha0; simp [analyticOrderNatAt_eq_zero_of_ne hh₂ hntop (by simp) h0]
        · have ha_pos := norm_pos_iff.mpr ha0
          rw [blaschkeFactor_apply_zero hR.1.ne' a, norm_div, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hR.1.le, Real.log_div ha_pos.ne' hR.1.ne',
            Real.log_div hR.1.ne' ha_pos.ne']; ring
      · simp [ha]
    have hsum_nn : 0 ≤ ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
        (analyticOrderNatAt h₂ a : ℝ) * Real.log (R / ‖a‖) := finsum_nonneg fun a ↦ by
      by_cases ha : a ∈ Metric.ball (0 : ℂ) R
      · by_cases ha0 : a = 0
        · subst ha0; simp [div_zero]
        · simpa [ha, finsum_true] using mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr ha0)).mpr
              (mem_ball_zero_iff.mp ha).le))
      · simp [ha]
    have hca_inv_nn : 0 ≤ circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 R :=
      circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.posLog_nonneg
    have hca_inv_le : circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 R ≤ K₂ := by
      linarith [hpj0, hp_eq, hlog_ca, hca_pos_le, hsum0_eq]
    refine ⟨hca_inv_le, by linarith [hpj0, hp_eq, hlog_ca, hca_pos_le, hsum0_eq],
      fun w hw hw_ne ↦ ?_⟩
    have hpjw := poisson_jensen_formula hR.1 hh₂_cb.meromorphicOn hntop_cb
      (fun ζ hζ ↦ (hsph ζ hζ).1) hw (hh₂ w (hcb_sub (Metric.ball_subset_closedBall hw))) hw_ne
    have hsumw_eq :
        (∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
          (MeromorphicOn.divisor h₂ (Metric.closedBall 0 R) a : ℝ) *
            Real.log ‖blaschkeFactor R a w‖) =
          -(∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
            (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖)) := by
      rw [← finsum_neg_distrib]; refine finsum_congr fun a ↦ ?_
      by_cases ha : a ∈ Metric.ball (0 : ℂ) R <;> simp [ha, finsum_true, hdiv_eq]
    have hw_norm := mem_ball_zero_iff.mp hw
    have hR2w2 : 0 < R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hpois_le : -TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖h₂ ζ‖) 0 R w ≤
        (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ := by
      have h_ca_eq : -(circleAverage (poissonKernel 0 w • fun ζ ↦ Real.log ‖h₂ ζ‖) 0 R) =
          circleAverage (fun ζ ↦ -(poissonKernel 0 w ζ * Real.log ‖h₂ ζ‖)) 0 R := by
        rw [← neg_one_smul ℝ (circleAverage _ 0 R), ← circleAverage_fun_smul]
        exact circleAverage_congr_sphere fun ζ _ ↦ by simp [smul_eq_mul]
      rw [TauCeti.planarPoissonIntegral_def, h_ca_eq]
      have hcont_pk : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |R|) :=
        TauCeti.continuousOn_poissonKernel (c := (0 : ℂ)) (Set.disjoint_right.mp
          Metric.sphere_disjoint_ball (by simpa [abs_of_pos hR.1] using hw))
      have hci_neg := (hcont_pk.mul hcont_log).neg.circleIntegrable'
      have hker_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|, -(poissonKernel 0 w ζ * Real.log ‖h₂ ζ‖) ≤
          (4 / (R ^ 2 - ‖w‖ ^ 2)) * Real.posLog ‖h₂ ζ‖⁻¹ := fun ζ hζ ↦ by
        rw [abs_of_pos hR.1, Metric.mem_sphere, dist_zero_right] at hζ
        have hkn : 0 ≤ poissonKernel 0 w ζ := TauCeti.poissonKernel_nonneg
          (by rw [sub_zero, sub_zero, hζ]; exact hw_norm.le)
        have hpk_le : poissonKernel 0 w ζ ≤ 4 / (R ^ 2 - ‖w‖ ^ 2) := by
          rw [poissonKernel_def, sub_zero, sub_zero, hζ]
          have h1 : (R ^ 2 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 ≤ (R ^ 2 - ‖w‖ ^ 2) / (R - ‖w‖) ^ 2 :=
            div_le_div_of_nonneg_left hR2w2.le (pow_pos (sub_pos.mpr hw_norm) 2)
              (pow_le_pow_left₀ (sub_pos.mpr hw_norm).le
                (by linarith [norm_sub_norm_le ζ w, hζ]) 2)
          have h2 : (R ^ 2 - ‖w‖ ^ 2) / (R - ‖w‖) ^ 2 = (R + ‖w‖) ^ 2 / (R ^ 2 - ‖w‖ ^ 2) := by
            field_simp [(sub_pos.mpr hw_norm).ne', hR2w2.ne']; ring
          have h3 : (R + ‖w‖) ^ 2 / (R ^ 2 - ‖w‖ ^ 2) ≤ 4 / (R ^ 2 - ‖w‖ ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [hR.2, hw_norm, norm_nonneg w]) hR2w2.le
          linarith
        have hlog_le : -Real.log ‖h₂ ζ‖ ≤ Real.posLog ‖h₂ ζ‖⁻¹ := by
          linarith [Real.posLog_sub_posLog_inv (x := ‖h₂ ζ‖),
            (Real.posLog_nonneg : 0 ≤ Real.posLog ‖h₂ ζ‖)]
        exact (mul_le_mul_of_nonneg_left hlog_le hkn).trans_eq' (by ring) |>.trans
          (mul_le_mul_of_nonneg_right hpk_le Real.posLog_nonneg)
      calc circleAverage (fun ζ ↦ -(poissonKernel 0 w ζ * Real.log ‖h₂ ζ‖)) 0 R
          ≤ circleAverage (fun ζ ↦ (4 / (R ^ 2 - ‖w‖ ^ 2)) * Real.posLog ‖h₂ ζ‖⁻¹) 0 R :=
            circleAverage_mono hci_neg
              (continuousOn_const.mul hcont_inv).circleIntegrable' hker_le
        _ = (4 / (R ^ 2 - ‖w‖ ^ 2)) * circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 R := by
            have hsm := circleAverage_fun_smul (a := 4 / (R ^ 2 - ‖w‖ ^ 2))
              (f := fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) (c := (0 : ℂ)) (R := R)
            simp_rw [smul_eq_mul] at hsm; exact hsm
        _ ≤ (4 / (R ^ 2 - ‖w‖ ^ 2)) * K₂ :=
            mul_le_mul_of_nonneg_left hca_inv_le (div_nonneg (by norm_num) hR2w2.le)
    have hbw_nn : 0 ≤ ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
        (analyticOrderNatAt h₂ a : ℝ) * (-Real.log ‖blaschkeFactor R a w‖) :=
      finsum_nonneg fun a ↦ by
        by_cases ha : a ∈ Metric.ball (0 : ℂ) R
        · by_cases hwa : blaschkeFactor R a w = 0
          · simp [ha, hwa]
          · simpa [ha, finsum_true] using mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr
              (Real.log_nonpos (norm_pos_iff.mpr hwa).le
                (norm_blaschkeFactor_le_one_of_mem_closedBall hR.1
                  (mem_ball_zero_iff.mp ha) hw_norm.le)))
        · simp [ha]
    rw [Real.posLog_apply, Real.log_inv]
    exact max_le (add_nonneg (mul_nonneg (div_nonneg (by norm_num) hR2w2.le) hK₂_nn) hbw_nn)
      (by linarith [hpjw, hsumw_eq, hpois_le])
  refine ⟨hK₂_nn, hR_prop, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using hK₂_nn
  · obtain ⟨a_m, ha_m, ham⟩ := S.exists_mem_eq_sup' hSne (fun a ↦ ‖a‖)
    let r_lo := max (1 / 2) (S.sup' hSne (fun a ↦ ‖a‖))
    have hr_lo_lt : r_lo < 1 := max_lt (by norm_num) (ham ▸ mem_ball_zero_iff.mp (hS ha_m))
    obtain ⟨R, hR_Ioo, hR_tend, hR_sph⟩ := exists_seq_radii_tendsto_one hh₂ hntop hr_lo_lt
    have hR_bound : ∀ n : ℕ,
        (∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (R n / ‖a‖)) ≤ K₂ := fun n ↦ by
      have hR01 : R n ∈ Set.Ioo (0 : ℝ) 1 := ⟨by
        linarith [le_max_left (1 / 2) (S.sup' hSne (fun a ↦ ‖a‖)),
          le_max_left r_lo (1 - 1 / ((n : ℝ) + 2)), (hR_Ioo n).1], (hR_Ioo n).2⟩
      have hcb_sub' : Metric.closedBall (0 : ℂ) (R n) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hR01.2
      let D := MeromorphicOn.divisor h₂ (Metric.closedBall 0 (R n))
      let T : Finset ℂ := S ∪ (D.finiteSupport (isCompact_closedBall 0 (R n))).toFinset
      have hT_sub : (T : Set ℂ) ⊆ Metric.ball (0 : ℂ) (R n) := fun a ha ↦ by
        rcases Finset.mem_union.mp ha with haS | haD
        · rw [Metric.mem_ball, dist_zero_right]
          exact (S.le_sup' (fun x ↦ ‖x‖) haS).trans_lt ((le_max_right _ _).trans_lt
            ((le_max_left _ _).trans_lt (hR_Ioo n).1))
        · rw [Set.Finite.mem_toFinset] at haD; rw [Metric.mem_ball, dist_zero_right]
          have hD_le : ‖a‖ ≤ R n := by
            simpa [Metric.mem_closedBall, dist_zero_right] using D.supportWithinDomain haD
          exact lt_of_le_of_ne hD_le fun heq ↦
            haD (hR_sph n a (mem_sphere_zero_iff_norm.mpr heq)).1
      have hsupp_T : Metric.ball (0 : ℂ) (R n) ∩
          Function.support (fun a : ℂ ↦ (analyticOrderNatAt h₂ a : ℝ) * Real.log (R n / ‖a‖)) ⊆
          (T : Set ℂ) := fun a ⟨ha_b, ha_s⟩ ↦ by
        refine Finset.mem_coe.mpr (Finset.mem_union_right S ?_)
        rw [Set.Finite.mem_toFinset, Function.mem_support,
          MeromorphicOn.divisor_eq_analyticOrderNatAt (hh₂.mono hcb_sub').meromorphicOn
            (hh₂ a (hcb_sub' (Metric.ball_subset_closedBall ha_b)))
            (Metric.ball_subset_closedBall ha_b)]
        exact_mod_cast (fun hz ↦ ha_s (by simp [hz]) : analyticOrderNatAt h₂ a ≠ 0)
      calc ∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (R n / ‖a‖)
          ≤ ∑ a ∈ T, (analyticOrderNatAt h₂ a : ℝ) * Real.log (R n / ‖a‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun a ha _ ↦ by
              by_cases ha0 : a = 0
              · subst ha0; simp
              · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div
                  (norm_pos_iff.mpr ha0)).mpr (mem_ball_zero_iff.mp (hT_sub ha)).le))
        _ = ∑ᶠ a ∈ Metric.ball (0 : ℂ) (R n),
              (analyticOrderNatAt h₂ a : ℝ) * Real.log (R n / ‖a‖) :=
            (finsum_mem_eq_sum_of_subset _ hsupp_T hT_sub).symm
        _ ≤ K₂ := (hR_prop hR01 (hR_sph n)).2.1
    have hsum_tend :
        Tendsto (fun n ↦ ∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (R n / ‖a‖))
          atTop (𝓝 (∑ a ∈ S, (analyticOrderNatAt h₂ a : ℝ) * Real.log (1 / ‖a‖))) := by
      refine S.induction_on (by simp) fun a s has ih ↦ ?_
      simp only [Finset.sum_insert has]; refine Tendsto.add ?_ ih
      by_cases ha0 : a = 0
      · subst ha0; simp
      · exact tendsto_const_nhds.mul ((Real.continuousAt_log
          (div_ne_zero one_ne_zero (norm_ne_zero_iff.mpr ha0))).tendsto.comp
          (hR_tend.div_const ‖a‖))
    exact le_of_tendsto hsum_tend (Eventually.of_forall hR_bound)

/-- If `f` is meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and has bounded
type on the open upper half-plane, then `t ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)` is
integrable on `ℝ`. -/
theorem integrable_posLog_norm_div_one_add_sq_of_isBoundedTypeOn
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G) (hbt : IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume := by
  classical
  let G₀ := connectedComponentIn G Complex.I
  have hG₀_open : IsOpen G₀ := hGo.connectedComponentIn
  have hG₀ := uhpClosure_subset_cc hG
  have hf₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  by_cases htop : ∃ w ∈ G₀, meromorphicOrderAt f w = ⊤
  · exact (isBoundedType_degenerate hGo hG hf htop).1
  · push Not at htop
    let F := toMeromorphicNFOn f G₀
    obtain ⟨z₀, M₁, M₂, h₁, h₂, hM₁, hM₂, hh₁_an, hh₂_an, hb₁, hb₂, hh₂_0, hh₂_ntop, hF_quot,
      _⟩ := exists_bounded_disc_quotient_of_isBoundedTypeOn hG hf htop hbt
    obtain ⟨_, hR_prop, _⟩ := jensen_unitBall_bounds hM₂ hh₂_an hb₂ hh₂_0 hh₂_ntop
    let K₂ := Real.log M₂ - Real.log ‖h₂ 0‖
    obtain ⟨R, hR_Ioo, hR_tend, hR_sph⟩ :=
      exists_seq_radii_tendsto_one hh₂_an hh₂_ntop zero_lt_one
    have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
      have h12 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le zero_lt_two (by linarith)
      linarith [le_max_right (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)), (hR_Ioo n).1]
    let Φ : ℕ → ℝ → ENNReal :=
      fun n φ ↦ ENNReal.ofReal (Real.posLog ‖F (uhpCayleyMap z₀ (circleMap 0 (R n) φ))‖)
    have hΦ_meas : ∀ n, Measurable (Φ n) := fun n ↦ by
      have hsph_eq : ∀ φ, circleMap 0 (R n) φ ∈ Metric.sphere (0 : ℂ) (R n) := fun φ ↦ by
        rw [Metric.mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos (hR_pos n)]
      have hball_eq : ∀ φ, circleMap 0 (R n) φ ∈ Metric.ball (0 : ℂ) 1 := fun φ ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos (hR_pos n)]
        exact (hR_Ioo n).2
      have hΦ_eq : Φ n = fun φ ↦
          ENNReal.ofReal (Real.posLog ‖h₁ (circleMap 0 (R n) φ) / h₂ (circleMap 0 (R n) φ)‖) := by
        ext φ; dsimp only [Φ, F, G₀]; congr 2
        rw [hF_quot _ (hball_eq φ) (hR_sph n _ (hsph_eq φ)).2]
      rw [hΦ_eq]
      refine ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_posLog.measurable.comp (Continuous.measurable ?_))
      rw [continuous_iff_continuousAt]
      exact fun φ ↦ ((hh₁_an _ (hball_eq φ)).continuousAt.div
        (hh₂_an _ (hball_eq φ)).continuousAt (hR_sph n _ (hsph_eq φ)).2).norm.comp
        (continuous_circleMap 0 (R n)).continuousAt
    let B := (2 * Real.pi) * (Real.log M₁ + K₂)
    have hΦ_lint :
        ∀ n, ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), Φ n φ ≤ ENNReal.ofReal B := fun n ↦ by
      have hR01 : R n ∈ Set.Ioo (0 : ℝ) 1 := ⟨hR_pos n, (hR_Ioo n).2⟩
      have hsph_sub : Metric.sphere (0 : ℂ) (R n) ⊆ Metric.ball (0 : ℂ) 1 := fun ζ hζ ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right, hζ]; exact hR01.2
      have hcont_Fσ : ContinuousOn (fun ζ ↦ Real.posLog ‖F (uhpCayleyMap z₀ ζ)‖)
          (Metric.sphere (0 : ℂ) |R n|) := by
        rw [abs_of_pos hR01.1]
        exact (Real.continuous_posLog.comp_continuousOn (((hh₁_an.mono hsph_sub).continuousOn.div
          (hh₂_an.mono hsph_sub).continuousOn fun ζ hζ ↦ (hR_sph n ζ hζ).2).norm)).congr
          fun ζ hζ ↦ by
            dsimp only [F, G₀, Function.comp_def, Pi.div_apply]
            rw [hF_quot ζ (hsph_sub hζ) (hR_sph n ζ hζ).2]
      have hcont_inv : ContinuousOn (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹)
          (Metric.sphere (0 : ℂ) |R n|) := by
        rw [abs_of_pos hR01.1]
        exact Real.continuous_posLog.comp_continuousOn ((hh₂_an.mono
          hsph_sub).continuousOn.norm.inv₀ fun ζ hζ ↦ norm_ne_zero_iff.mpr (hR_sph n ζ hζ).2)
      have hca_le : circleAverage (fun ζ ↦ Real.posLog ‖F (uhpCayleyMap z₀ ζ)‖) 0 (R n) ≤
          Real.log M₁ + K₂ := by
        have hm := circleAverage_mono hcont_Fσ.circleIntegrable'
          (continuousOn_const.add hcont_inv).circleIntegrable' fun ζ hζ ↦ by
            rw [abs_of_pos hR01.1] at hζ; dsimp only [F, G₀]
            rw [hF_quot ζ (hsph_sub hζ) (hR_sph n ζ hζ).2]
            exact posLog_quot_le hM₁ (hb₁ ζ (hsph_sub hζ))
        dsimp only [Pi.add_def] at hm
        have hadd : circleAverage (fun ζ ↦ Real.log M₁ + Real.posLog ‖h₂ ζ‖⁻¹) 0 (R n) =
            Real.log M₁ + circleAverage (fun ζ ↦ Real.posLog ‖h₂ ζ‖⁻¹) 0 (R n) := by
          rw [← Pi.add_def, circleAverage_add (circleIntegrable_const _ _ _)
            hcont_inv.circleIntegrable', circleAverage_const]
        linarith [hm, hadd, (hR_prop hR01 (hR_sph n)).1]
      rw [Real.circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ Real.two_pi_pos] at hca_le
      have hset_int : ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          Real.posLog ‖F (uhpCayleyMap z₀ (circleMap 0 (R n) φ))‖ ≤ B := by
        rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le Real.two_pi_pos.le]; simpa [B] using hca_le
      have hi_on : IntegrableOn
          (fun φ ↦ Real.posLog ‖F (uhpCayleyMap z₀ (circleMap 0 (R n) φ))‖)
          (Set.Ioo 0 (2 * Real.pi)) volume := by
        rw [IntegrableOn, MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← IntegrableOn,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
        simpa [CircleIntegrable] using hcont_Fσ.circleIntegrable'
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi_on
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)]
      exact ENNReal.ofReal_le_ofReal hset_int
    let ψ : ℝ → ℝ := fun φ ↦ (z₀ : ℂ).re - (z₀ : ℂ).im * Real.cot (φ / 2)
    let ψ' : ℝ → ℝ := fun φ ↦ (z₀ : ℂ).im / (2 * Real.sin (φ / 2) ^ 2)
    let Cz : ℝ := 2 + 2 * (z₀ : ℂ).re ^ 2 + (z₀ : ℂ).im ^ 2
    obtain ⟨hd_ψ, hinj_ψ, himg_ψ, hjac_ψ⟩ := cayley_cot_jacobian_props z₀
    obtain ⟨hC_count, hC_nhds, hC_eq⟩ := exists_countable_toMeromorphicNFOn_eq hG₀_open hG₀ hf₀
    let C : Set ℂ := {z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}
    let bad : Set ℝ := Set.Ioo (0 : ℝ) (2 * Real.pi) ∩
      (ψ ⁻¹' ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' C))
    have hbad_count : bad.Countable := Set.MapsTo.countable_of_injOn (f := ψ) (fun _ h ↦ h.2)
      (hinj_ψ.mono Set.inter_subset_left) (hC_count.preimage Complex.ofReal_injective)
    have hm0 : (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) bad = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hbad_count.measure_zero _))
    have hlim_ae : (fun φ : ℝ ↦ liminf (fun n ↦ Φ n φ) atTop) =ᵐ[volume.restrict
        (Set.Ioo (0 : ℝ) (2 * Real.pi))]
        fun φ ↦ ENNReal.ofReal (Real.posLog ‖f ((ψ φ : ℝ) : ℂ)‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        measure_eq_zero_iff_ae_notMem.mp hm0] with φ hφ_Ioo hφ_nbad
      have hnotC : ((ψ φ : ℝ) : ℂ) ∈ {z : ℂ | 0 ≤ z.im} \ C :=
        ⟨by simp, fun hmem ↦ hφ_nbad ⟨hφ_Ioo, hmem⟩⟩
      obtain ⟨hexp_ne, hσ_eq⟩ := cayley_exp_I_eq_cot z₀ hφ_Ioo
      have hcm_tend : Tendsto (fun n ↦ circleMap 0 (R n) φ) atTop
          (𝓝 (Complex.exp ((φ : ℂ) * Complex.I))) := by
        have h1 : Complex.exp ((φ : ℂ) * Complex.I) = circleMap 0 1 φ := by simp [circleMap]
        exact h1 ▸ (continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const)).continuousAt.tendsto.comp hR_tend
      have hσ_cont : ContinuousAt (uhpCayleyMap z₀) (Complex.exp ((φ : ℂ) * Complex.I)) :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hexp_ne.symm)
      have hf_an : AnalyticAt ℂ f ((ψ φ : ℝ) : ℂ) := by_contra fun hna ↦ hnotC.2 ⟨hna, by simp⟩
      have hF_tend : Tendsto (fun n ↦ F (uhpCayleyMap z₀ (circleMap 0 (R n) φ))) atTop
          (𝓝 (f ((ψ φ : ℝ) : ℂ))) := by
        rw [← (hC_eq _ hnotC).1]
        exact (hf_an.continuousAt.congr (hC_nhds _ hnotC).symm).tendsto.comp
          (hσ_eq ▸ hσ_cont.tendsto.comp hcm_tend)
      exact ((ENNReal.continuous_ofReal.continuousAt.comp
        Real.continuous_posLog.continuousAt).tendsto.comp hF_tend.norm).liminf_eq
    have hFatou : ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.posLog ‖f ((ψ φ : ℝ) : ℂ)‖) ≤ ENNReal.ofReal B := by
      rw [← lintegral_congr_ae hlim_ae]
      exact (MeasureTheory.lintegral_liminf_le hΦ_meas).trans
        (liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ hb.exists.choose_spec.trans (hΦ_lint _))
    have hjac_lint : ∫⁻ t : ℝ, ENNReal.ofReal (Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) ≤
        ENNReal.ofReal (Cz / (2 * (z₀ : ℂ).im)) * ENNReal.ofReal B := by
      let g : ℝ → ENNReal := fun t ↦ ENNReal.ofReal (Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2))
      rw [show ∫⁻ t : ℝ, g t = ∫⁻ t in ψ '' Set.Ioo (0 : ℝ) (2 * Real.pi), g t by
        rw [himg_ψ, Measure.restrict_univ],
        MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
          (fun φ hφ ↦ (hd_ψ φ hφ).hasDerivWithinAt) hinj_ψ g]
      refine (setLIntegral_mono' (g := fun φ ↦ ENNReal.ofReal (Cz / (2 * (z₀ : ℂ).im)) *
          ENNReal.ofReal (Real.posLog ‖f ((ψ φ : ℝ) : ℂ)‖)) measurableSet_Ioo fun φ hφ ↦
          ?_).trans ?_
      · have hCz_nn : 0 ≤ Cz / (2 * (z₀ : ℂ).im) :=
          div_nonneg (by dsimp only [Cz]; positivity) (mul_pos (by norm_num) z₀.im_pos).le
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hCz_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |ψ' φ| * (Real.posLog ‖f ((ψ φ : ℝ) : ℂ)‖ / (1 + ψ φ ^ 2))
            = (|ψ' φ| / (1 + ψ φ ^ 2)) * Real.posLog ‖f ((ψ φ : ℝ) : ℂ)‖ := by ring
          _ ≤ (Cz / (2 * (z₀ : ℂ).im)) * Real.posLog ‖f ((ψ φ : ℝ) : ℂ)‖ :=
              mul_le_mul_of_nonneg_right (hjac_ψ φ hφ).2 Real.posLog_nonneg
      · rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left hFatou (by simp)
    have hae_meas :
        AEStronglyMeasurable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume := by
      have huniv : (⋃ n : ℕ, Set.Ioc (-(n : ℝ)) n) = Set.univ := by
        ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt |t|
        exact ⟨n, by linarith [neg_abs_le t], (le_abs_self t).trans hn.le⟩
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← huniv,
        aestronglyMeasurable_iUnion_iff]
      intro n
      have hle_n : (-(n : ℝ)) ≤ n := by linarith [show (0 : ℝ) ≤ n by positivity]
      have hae_num := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_n).mp
        (intervalIntegrable_posLog_norm_ofReal hG hf (-n) n)).aestronglyMeasurable
      have hinv_m : AEStronglyMeasurable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
          (volume.restrict (Set.Ioc (-(n : ℝ)) n)) :=
        (continuous_const.add (continuous_pow 2)).measurable.inv.aestronglyMeasurable
      exact (hae_num.mul hinv_m).congr (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
    exact ⟨hae_meas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      div_nonneg Real.posLog_nonneg (by positivity))).mpr (hjac_lint.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩

end DiscPullbackAndIntegrability

end ValueDistribution
