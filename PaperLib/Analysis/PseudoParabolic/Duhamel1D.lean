module

public import PaperLib.Analysis.PseudoParabolic.Nemytskii1D
public import PaperLib.Analysis.PseudoParabolic.Resolvent1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Pseudo-Parabolic Duhamel Integral on `W^{k,2}(ℝ)`

This module develops the inhomogeneous Duhamel operator for the 1D dispersive-dissipative
pseudo-parabolic equation
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = G` (`α > 0`, `β ≥ 0`, `γ ≥ 0`, `δ ∈ ℝ`):

- `TauCeti.pseudoParabolicDuhamel1D`: `W(t) = ∫ s in τ..t, S(t - s) (R_α G(s)) ∈ W^{k+2,2}(ℝ)`.
- Algebraic, contraction, continuity, and `γ = δ = 0` `W^{3,2}(ℝ)` bounds
  (`pseudoParabolicDuhamel1D_self`, `pseudoParabolicDuhamel1D_sub`,
  `norm_pseudoParabolicDuhamel1D_le`, `norm_pseudoParabolicDuhamel1D_le_of_bound`,
  `norm_integral_helmholtzDerivResolvent1D_le`, `continuousOn_pseudoParabolicDuhamel1D`,
  `norm_pseudoParabolicDuhamel1D_wkp3_zero_disp_le`).

Parabolic `C⁰_t W^{k+3,2} ∩ L²_t W^{k+4,2}` regularity for `γ > 0` lives in
`PaperLib.Analysis.PseudoParabolic.DuhamelParabolic1D`.

## Main declarations

* `TauCeti.pseudoParabolicDuhamel1D`, `TauCeti.norm_pseudoParabolicDuhamel1D_le`,
  `TauCeti.norm_pseudoParabolicDuhamel1D_le_of_bound`,
  `TauCeti.norm_integral_helmholtzDerivResolvent1D_le`,
  `TauCeti.continuousOn_pseudoParabolicDuhamel1D`,
  `TauCeti.norm_pseudoParabolicDuhamel1D_wkp3_zero_disp_le`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal FourierTransform Real Topology

/-! ### 0. Shared Fourier, Cauchy–Schwarz, and Product-Space Helpers -/

private lemma wkpFourier1D_lowerOrder (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpFourier1D k (Wkp.lowerOrder k u) = wkpFourier1D (k + 1) u := by
  rw [wkpFourier1D_def, wkpFourier1D_def, wkpValue1D_lowerOrder]

private lemma norm_two_pi_I_mul (ξ : ℝ) :
    ‖2 * Real.pi * Complex.I * (ξ : ℂ)‖ = |2 * Real.pi * ξ| := by
  rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma wkp_eq_of_wkpFourier1D_ae_eq {k : ℕ} {u v : Wkp (volume : Measure ℝ) ⊤ 2 k}
    (h : (wkpFourier1D k u : ℝ → ℂ) =ᵐ[volume] wkpFourier1D k v) : u = v := by
  have hF : wkpFourier1D k u = wkpFourier1D k v := Lp.ext h
  rw [wkpFourier1D_def, wkpFourier1D_def] at hF
  have hcomp := (Lp.fourierTransformₗᵢ ℝ ℂ).injective hF
  refine wkpValue1D_injective k (Lp.ext ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (wkpValue1D k u),
    Complex.ofRealCLM.coeFn_compLp (wkpValue1D k v),
    EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hcomp)] with x h1 h2 h3
  exact Complex.ofReal_injective (by simpa [h1, h2] using h3)

private lemma integrable_weight_norm_wkpFourier1D_sq {j k : ℕ} (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2) volume := by
  have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
    (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u)))
  refine ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr ?_
  filter_upwards [fourier_wkpIterDeriv1D_ae j k hjk u] with ξ hξ
  rw [hξ, norm_mul, norm_pow, mul_pow, norm_two_pi_I_mul, ← pow_mul, mul_comm j 2, pow_mul,
    sq_abs, ← pow_mul]

private lemma norm_sq_wkp_eq_sum_integral_fourier (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1),
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j.1) * ‖wkpFourier1D k u ξ‖ ^ 2 := by
  rw [norm_sq_wkp_eq_sum_iterDeriv1D k u]
  exact Finset.sum_congr rfl fun j _ ↦
    norm_sq_wkpIterDeriv1D_eq_integral j.1 k (Nat.lt_succ_iff.mp j.2) u

private lemma sq_integral_norm_le_length_mul_integral_sq {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
    (hg : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b) :
    (∫ s in a..b, |g s|) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hg2 : MemLp g 2 μ := by
    rw [memLp_two_iff_integrable_sq hg_meas]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq h1 hg2.abs
  have hlen : ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μ = b - a := by
    simp [μ, Measure.real, Real.volume_Ioc, hab]
  rw [hlen] at hcs
  simpa only [one_mul, Pi.abs_apply, sq_abs, intervalIntegral.integral_of_le hab] using hcs

private lemma intervalIntegrable_of_sq_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {φ : ℝ → E}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc a b)))
    (hφ2 : IntervalIntegrable (fun s ↦ ‖φ s‖ ^ 2) volume a b) :
    IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  set μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hmem2 : MemLp φ 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hφ_meas]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφ2
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  exact memLp_one_iff_integrable.mp (hmem2.mono_exponent one_le_two)

/-! ### 1. Inhomogeneous Duhamel Integral `W(t) = ∫_τ^t S(t - s) R_α G(s) ds` -/

section DuhamelBase

variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ)

/-- **Inhomogeneous pseudo-parabolic Duhamel integral**:
`W(t) = ∫ s in τ..t, S(t - s) (R_α G(s)) ∈ W^{k+2,2}(ℝ)` for forcing `G : ℝ → W^{k,2}(ℝ)`. -/
def pseudoParabolicDuhamel1D (k : ℕ) (τ t : ℝ)
    (G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k) : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) :=
  ∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
    (helmholtzResolvent1D α hα k (G s))

theorem pseudoParabolicDuhamel1D_def (k : ℕ) (τ t : ℝ)
    (G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t G =
      ∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
        (helmholtzResolvent1D α hα k (G s)) := by
  rfl

@[simp]
theorem pseudoParabolicDuhamel1D_self (k : ℕ) (τ : ℝ)
    (G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ τ G = 0 := by
  simp [pseudoParabolicDuhamel1D]

theorem pseudoParabolicDuhamel1D_sub (k : ℕ) (τ t : ℝ)
    (G₁ G₂ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k)
    (hG₁ : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
        (helmholtzResolvent1D α hα k (G₁ s))) volume τ t)
    (hG₂ : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
        (helmholtzResolvent1D α hα k (G₂ s))) volume τ t) :
    pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t G₁ -
        pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t G₂ =
      pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t (fun s ↦ G₁ s - G₂ s) := by
  simp only [pseudoParabolicDuhamel1D]
  rw [← intervalIntegral.integral_sub hG₁ hG₂]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_sub]

/-- Joint continuity of `(t, s) ↦ S(t - s) (u s)` when `u : ℝ → W^{k,2}(ℝ)` is continuous on
`S`. -/
theorem continuousOn_pseudoParabolicSemigroup1D_comp (k : ℕ) {S : Set ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hu : ContinuousOn u S) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (p.1 - p.2) (u p.2)) (Set.univ ×ˢ S) := by
  intro ⟨t₀, s₀⟩ ⟨_, hs₀⟩
  have h1 : Tendsto (fun p : ℝ × ℝ ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (p.1 - p.2) (u p.2 - u s₀))
      (𝓝[Set.univ ×ˢ S] (t₀, s₀)) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by
      simpa using ((hu s₀ hs₀).tendsto.sub_const (u s₀)).norm.comp
        (continuousWithinAt_snd (s := Set.univ ×ˢ S).tendsto_nhdsWithin
          (fun p (hp : p ∈ Set.univ ×ˢ S) ↦ hp.2)))
    filter_upwards with p
    simpa [sub_zero] using norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ k (p.1 - p.2)
      (u p.2 - u s₀)
  have h2 : Tendsto (fun p : ℝ × ℝ ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (p.1 - p.2) (u s₀))
      (𝓝[Set.univ ×ˢ S] (t₀, s₀))
      (𝓝 (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t₀ - s₀) (u s₀))) := by
    have hc := (continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ δ k (u s₀)).comp
      (continuous_fst.sub continuous_snd)
    exact hc.continuousWithinAt
  have hsum := h1.add h2
  rw [zero_add] at hsum
  exact hsum.congr fun p ↦ by rw [map_sub, sub_add_cancel]

/-- Continuity of `s ↦ S(t - s) (R_α G(s))` on `[τ, T]` whenever `G` is continuous on `[τ, T]`. -/
theorem continuousOn_pseudoParabolicDuhamel1D_integrand (k : ℕ) {τ T : ℝ} (t : ℝ)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hG : ContinuousOn G (Set.Icc τ T)) :
    ContinuousOn (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
        (helmholtzResolvent1D α hα k (G s))) (Set.Icc τ T) := by
  have hu : ContinuousOn (fun s ↦ helmholtzResolvent1D α hα k (G s)) (Set.Icc τ T) :=
    (helmholtzResolvent1D α hα k).continuous.comp_continuousOn hG
  exact (continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ (k + 2) hu).comp
    (f := fun s : ℝ ↦ (t, s)) (continuous_const.prodMk continuous_id).continuousOn
    (fun s hs ↦ ⟨Set.mem_univ t, hs⟩)

/-- Strong measurability of `s ↦ S(t - s) (u s)` on `(a, b]` when `u` is a.e. strongly
measurable on `(a, b]`. -/
theorem aestronglyMeasurable_pseudoParabolicSemigroup1D_comp (k : ℕ) {a b : ℝ} (t : ℝ)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioc a b))) :
    AEStronglyMeasurable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s))
      (volume.restrict (Set.Ioc a b)) := by
  classical
  let μ := volume.restrict (Set.Ioc a b)
  let u' := hu_meas.mk u
  have hu'_sm : StronglyMeasurable u' := hu_meas.stronglyMeasurable_mk
  let approx := hu'_sm.approx
  have happ (n : ℕ) : AEStronglyMeasurable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (approx n s)) μ := by
    have heq : (fun s ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (approx n s)) =
        fun s ↦ ∑ v ∈ (approx n).range, (approx n ⁻¹' {v}).indicator
          (fun s ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) v) s := by
      ext s
      rw [Finset.sum_eq_single (approx n s)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro hnot; exact absurd ((approx n).mem_range_self s) hnot
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦ ?_
    exact (((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ δ k v).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).indicator
      ((approx n).measurableSet_preimage {v})
  refine aestronglyMeasurable_of_tendsto_ae atTop happ ?_
  filter_upwards [hu_meas.ae_eq_mk] with s hs
  rw [hs]
  exact ((pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s)).continuous.tendsto
    (u' s)).comp (hu'_sm.tendsto_approx s)

/-- Interval integrability of the Duhamel integrand `s ↦ S(t - s) (R_α G(s))` on `[τ, t]` whenever
`G` is a.e. strongly measurable and `‖G‖` is interval integrable on `[τ, t]`. -/
theorem intervalIntegrable_pseudoParabolicDuhamel1D_integrand (k : ℕ) {τ t : ℝ} (ht : τ ≤ t)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ t)))
    (hG_int : IntervalIntegrable (fun s ↦ ‖G s‖) volume τ t) :
    IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
        (helmholtzResolvent1D α hα k (G s))) volume τ t := by
  have hmeas := aestronglyMeasurable_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ (k + 2) t
    ((helmholtzResolvent1D α hα k).continuous.comp_aestronglyMeasurable hG_meas)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hG_int ⊢
  refine (hG_int.const_mul (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k))).mono' hmeas
    (.of_forall fun s ↦ ?_)
  refine (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ (k + 2) (t - s) _).trans ?_
  exact ((helmholtzResolvent1D α hα k).le_opNorm (G s)).trans
    (mul_le_mul_of_nonneg_right (opNorm_helmholtzResolvent1D_le α hα k) (norm_nonneg _))

/-- Basic contraction bound for `W(t) ∈ W^{k+2,2}(ℝ)` using `‖R_α‖` and `‖S(t - s)‖ ≤ 1`:
`‖W(t)‖_{W^{k+2,2}} ≤ ‖R_α‖ * ∫_τ^t ‖G(s)‖_{W^{k,2}} ds` (`τ ≤ t`). -/
theorem norm_pseudoParabolicDuhamel1D_le (k : ℕ) {τ t : ℝ} (ht : τ ≤ t)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG : IntervalIntegrable (fun s ↦ ‖G s‖) volume τ t) :
    ‖pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t G‖ ≤
      (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) * ∫ s in τ..t, ‖G s‖ := by
  have hbd : ∀ s ∈ Set.Ioc τ t,
      ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
          (helmholtzResolvent1D α hα k (G s))‖ ≤
        (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) * ‖G s‖ := fun s _ ↦ by
    refine (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ (k + 2) (t - s) _).trans ?_
    exact ((helmholtzResolvent1D α hα k).le_opNorm (G s)).trans
      (mul_le_mul_of_nonneg_right (opNorm_helmholtzResolvent1D_le α hα k) (norm_nonneg _))
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall hbd)
    (hG.const_mul _)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]

/-- `W^{k+2,2}(ℝ)` bound on `W(t)` when `G` is uniformly bounded by `B` on `(τ, t]`. -/
theorem norm_pseudoParabolicDuhamel1D_le_of_bound (k : ℕ) {τ t B : ℝ} (ht : τ ≤ t)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hG : ∀ s ∈ Set.Ioc τ t, ‖G s‖ ≤ B) :
    ‖pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t G‖ ≤
      (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) * B * (t - τ) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := t)
    (C := (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) * B)
    (f := fun s ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s)
      (helmholtzResolvent1D α hα k (G s))) fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      refine (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ (k + 2) (t - s) _).trans ?_
      refine ((helmholtzResolvent1D α hα k).le_opNorm (G s)).trans ?_
      exact mul_le_mul (opNorm_helmholtzResolvent1D_le α hα k) (hG s hs)
        (norm_nonneg _) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h1
  exact h1

/-- Explicit `H³` (`W^{3,2}(ℝ)`) Duhamel estimate for the non-dispersive `γ = δ = 0` regime when
`F` is uniformly bounded in `W^{1,2}(ℝ)` on `(τ, t]`:
`‖∫_τ^t S(t - s) R_α F(s) ds‖_{W^{3,2}} ≤ (max 1 α⁻¹ * √8) * B_F * (t - τ)`. -/
theorem norm_pseudoParabolicDuhamel1D_wkp3_zero_disp_le {τ t B_F : ℝ} (ht : τ ≤ t)
    {F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 1} (hF : ∀ s ∈ Set.Ioc τ t, ‖F s‖ ≤ B_F) :
    ‖pseudoParabolicDuhamel1D α hα β hβ 0 le_rfl 0 1 τ t F‖ ≤
      (max 1 α⁻¹ * Real.sqrt 8) * B_F * (t - τ) := by
  simpa only [show ((1 : ℕ) + 3 : ℝ) * 2 ^ (1 : ℕ) = 8 by norm_num] using
    norm_pseudoParabolicDuhamel1D_le_of_bound α hα β hβ 0 le_rfl 0 1 ht hF

/-- `W^{k+1,2}(ℝ)` Duhamel estimate for derivative-type forcing `∂_x g(s)` in the mild equation:
`‖∫_τ^t S(t - s) R_α ∂_x g(s) ds‖_{W^{k+1,2}} ≤ C * ∫_τ^t ‖g(s)‖_{W^{k,2}} ds` (`τ ≤ t`). -/
theorem norm_integral_helmholtzDerivResolvent1D_le (k : ℕ) {τ t : ℝ} (ht : τ ≤ t)
    {g : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hg : IntervalIntegrable (fun s ↦ ‖g s‖) volume τ t) :
    ‖∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 1) (t - s)
        (helmholtzDerivResolvent1D α hα k (g s))‖ ≤
      (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) * ∫ s in τ..t, ‖g s‖ := by
  have hbd : ∀ s ∈ Set.Ioc τ t,
      ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 1) (t - s)
          (helmholtzDerivResolvent1D α hα k (g s))‖ ≤
        (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) * ‖g s‖ := fun s _ ↦ by
    refine (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ (k + 1) (t - s) _).trans ?_
    exact ((helmholtzDerivResolvent1D α hα k).le_opNorm (g s)).trans
      (mul_le_mul_of_nonneg_right (opNorm_helmholtzDerivResolvent1D_le α hα k) (norm_nonneg _))
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall hbd)
    (hg.const_mul _)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]

/-- Continuity in `t ∈ [τ, T]` of `t ↦ ∫_τ^t S(t - s) (u s) ds` in `W^{k,2}(ℝ)` whenever `u` is
continuous on `[τ, T]`. -/
theorem continuousOn_integral_pseudoParabolicSemigroup1D (k : ℕ) {τ T : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hu : ContinuousOn u (Set.Icc τ T)) :
    ContinuousOn (fun t ↦ ∫ s in τ..t,
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)) (Set.Icc τ T) := by
  have hc_pair : ContinuousOn (fun p : ℝ × ℝ ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (p.1 - p.2) (u p.2))
      (Set.Icc τ T ×ˢ Set.Icc τ T) :=
    (continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ k hu).mono
      (Set.prod_mono_left (Set.subset_univ _))
  have hcomp_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc τ T, ‖u s‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    exact ⟨max B 0, le_max_right _ _, fun s hs ↦ (hB s hs).trans (le_max_left _ _)⟩
  obtain ⟨B, hB_nn, hB⟩ := hcomp_bd
  have hc_s (t : ℝ) : ContinuousOn (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)) (Set.Icc τ T) :=
    (continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ k hu).comp
      (f := fun s : ℝ ↦ (t, s)) (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Set.mem_univ t, hs⟩)
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hτT : τ ≤ T := ht₀.1.trans ht₀.2
  have ht_pos : 0 < T - τ + 1 := by linarith
  let ε₁ := ε / (2 * (T - τ + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (p.1 - p.2) (u p.2))
      (Set.Icc τ T ×ˢ Set.Icc τ T) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc_pair
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε₁ hε₁
  let δ₀ := min δ₁ (ε / (2 * (B + 1)))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (by positivity)
  refine ⟨δ₀, hδ₀, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hint_t₀ : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t₀ - s) (u s)) volume τ t₀ :=
    ((hc_s t₀).mono (Set.Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
  have hint_t_at_t₀ : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)) volume τ t₀ :=
    ((hc_s t).mono (Set.Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
  have hint_t_tail : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)) volume t₀ t := by
    rcases le_total t₀ t with h | h
    · exact ((hc_s t).mono (Set.Icc_subset_Icc ht₀.1 ht.2)).intervalIntegrable_of_Icc h
    · exact (((hc_s t).mono (Set.Icc_subset_Icc ht.1 ht₀.2)).intervalIntegrable_of_Icc h).symm
  have hsplit : (∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)) -
      (∫ s in τ..t₀, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t₀ - s) (u s)) =
      (∫ s in τ..t₀, (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s) -
        pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t₀ - s) (u s))) +
      ∫ s in t₀..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_t_at_t₀ hint_t_tail,
      intervalIntegral.integral_sub hint_t_at_t₀ hint_t₀]
    abel
  rw [hsplit]
  have hnorm1 : ‖∫ s in τ..t₀, (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s) -
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t₀ - s) (u s))‖ ≤ ε / 2 := by
    have hbd_in : ∀ s ∈ Set.uIoc τ t₀,
        ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s) -
          pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t₀ - s) (u s)‖ ≤ ε₁ := fun s hs ↦ by
      rw [Set.uIoc_of_le ht₀.1] at hs
      have hsIcc : s ∈ Set.Icc τ T := ⟨hs.1.le, hs.2.trans ht₀.2⟩
      have hd_pair : dist (t, s) (t₀, s) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist.trans_le (min_le_left _ _)
      rw [← dist_eq_norm]
      exact (huc (t, s) ⟨ht, hsIcc⟩ (t₀, s) ⟨ht₀, hsIcc⟩ hd_pair).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_in
    rw [abs_of_nonneg (sub_nonneg.mpr ht₀.1)] at hle
    refine hle.trans ?_
    dsimp only [ε₁]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [ht₀.2]
  have hnorm2 : ‖∫ s in t₀..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)‖ <
      ε / 2 := by
    have hbd_in : ∀ s ∈ Set.uIoc t₀ t,
        ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t - s) (u s)‖ ≤ B := fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc τ T := by
        rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ht₀.1.trans h1.le, h2.trans ht.2⟩
        · exact ⟨ht.1.trans h1.le, h2.trans ht₀.2⟩
      exact (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ k (t - s) (u s)).trans
        (hB s hsIcc)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_in
    have hdist' : |t - t₀| < ε / (2 * (B + 1)) := by
      simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
    have hmul : B * |t - t₀| ≤ (B + 1) * |t - t₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hdiv : (B + 1) * |t - t₀| < ε / 2 := by
      rw [← lt_div_iff₀' (by positivity : 0 < B + 1)]
      refine hdist'.trans_eq ?_
      rw [div_div, mul_comm]
    exact hle.trans_lt (hmul.trans_lt hdiv)
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Continuity in `t ∈ [τ, T]` of `t ↦ W(t)` in `W^{k+2,2}(ℝ)` whenever `G` is continuous on
`[τ, T]`. -/
theorem continuousOn_pseudoParabolicDuhamel1D (k : ℕ) {τ T : ℝ}
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hG : ContinuousOn G (Set.Icc τ T)) :
    ContinuousOn (fun t ↦ pseudoParabolicDuhamel1D α hα β hβ γ hγ δ k τ t G) (Set.Icc τ T) :=
  continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2)
    ((helmholtzResolvent1D α hα k).continuous.comp_continuousOn hG)

end DuhamelBase

end TauCeti
