module

public import PaperLib.Analysis.PseudoParabolic.Duhamel1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Parabolic Smoothing and Maximal `L²_t` Regularity for the 1D Pseudo-Parabolic Duhamel Operator

This module develops the parabolic `C⁰_t W^{k+3,2}(ℝ) ∩ L²_t W^{k+4,2}(ℝ)` regularity theory for
the inhomogeneous 1D pseudo-parabolic Duhamel operator
`W(t) = ∫ s in τ..t, S(t - s) (R_α G(s))` when `γ > 0` (`α > 0`, `β ≥ 0`, `δ ∈ ℝ`):

- `TauCeti.pseudoParabolicDuhamel1DSmooth`: canonical smooth lift of `W(t)` in `W^{k+3,2}(ℝ)`.
- `TauCeti.lowerOrder_pseudoParabolicDuhamel1DSmooth`: order-lowering compatibility with
  `TauCeti.pseudoParabolicDuhamel1D`.
- `TauCeti.pseudoParabolicDuhamel1DSmooth_self`, `TauCeti.pseudoParabolicDuhamel1DSmooth_sub`:
  initial vanishing and linearity in `G₁ - G₂`.
- `TauCeti.norm_pseudoParabolicDuhamel1DSmooth_le`: explicit `W^{k+3,2}(ℝ)` estimate in terms of
  `√(2 * (t - τ) + (1 + α) / (2 * γ)) * √(∫ s in τ..t, ‖G s‖ ^ 2)`.
- `TauCeti.continuousOn_pseudoParabolicDuhamel1DSmooth`: continuity in `t ∈ [τ, T]` in
  `W^{k+3,2}(ℝ)` for `G ∈ L²(τ, T; W^{k,2}(ℝ))`.
- `TauCeti.exists_pseudoParabolicDuhamel1D_lift4_and_L2_bound`: existence of an a.e. `W^{k+4,2}(ℝ)`
  lift `W4` with `Wkp.lowerOrder (k + 3) (W4 t) = pseudoParabolicDuhamel1DSmooth ... τ t G` a.e.
  and maximal `L²(τ, T; W^{k+3,2}(ℝ))` bound on `∂_x W4`.

## Main declarations

* `TauCeti.pseudoParabolicDuhamel1DSmooth`
* `TauCeti.lowerOrder_pseudoParabolicDuhamel1DSmooth`
* `TauCeti.pseudoParabolicDuhamel1DSmooth_self`
* `TauCeti.pseudoParabolicDuhamel1DSmooth_sub`
* `TauCeti.norm_pseudoParabolicDuhamel1DSmooth_le`
* `TauCeti.continuousOn_pseudoParabolicDuhamel1DSmooth`
* `TauCeti.exists_pseudoParabolicDuhamel1D_lift4_and_L2_bound`
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal FourierTransform Real Topology

namespace TauCeti

/-! ### 0. Shared Fourier, Symbol, and Elementary Integral Helpers -/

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
    EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hcomp)] with _ h1 h2 h3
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

private lemma intervalIntegrable_of_sq_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {φ : ℝ → E}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc a b)))
    (hφ2 : IntervalIntegrable (fun s ↦ ‖φ s‖ ^ 2) volume a b) :
    IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  exact memLp_one_iff_integrable.mp (((memLp_two_iff_integrable_sq_norm hφ_meas).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφ2)).mono_exponent one_le_two)

private lemma re_pseudoParabolicSymbol_ge_of_one_le_local {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (δ ξ : ℝ) (hω : 1 ≤ (2 * Real.pi * ξ) ^ 2) :
    γ / (1 + α) * (2 * Real.pi * ξ) ^ 2 ≤ (pseudoParabolicSymbol α β γ δ ξ).re := by
  rw [re_pseudoParabolicSymbol, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity : 0 < 1 + α * (2 * Real.pi * ξ) ^ 2)]
  have h1 : 1 + α * (2 * Real.pi * ξ) ^ 2 ≤ (1 + α) * (2 * Real.pi * ξ) ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ * (2 * Real.pi * ξ) ^ 2)
  have h3 : (2 * Real.pi * ξ) ^ 4 = ((2 * Real.pi * ξ) ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (2 * Real.pi * ξ), show 0 ≤ β * (2 * Real.pi * ξ) ^ 2 * (1 + α) by
    positivity]

private lemma integral_exp_decay_le_local (c T : ℝ) :
    ∫ t in (0 : ℝ)..T, c * Real.exp (-c * t) ≤ 1 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-c * s)) (c * Real.exp (-c * t)) t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).const_mul (-c)).exp.neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ c * Real.exp (-c * x)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, sub_neg_eq_add]; linarith [Real.exp_pos (-c * T)]

private lemma integral_exp_neg_sub_le_inv {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ s in a..b, Real.exp (-c * (b - s)) ≤ c⁻¹ := by
  rw [show ∫ s in a..b, Real.exp (-c * (b - s)) = ∫ r in (0 : ℝ)..(b - a), Real.exp (-c * r) by
    simpa only [sub_self] using
      intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (-c * r)) b (a := a) (b := b),
    inv_eq_one_div, le_div_iff₀' hc, ← intervalIntegral.integral_const_mul]
  exact integral_exp_decay_le_local c (b - a)

private lemma integral_exp_neg_sub_left_le_inv {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ t in a..b, Real.exp (-c * (t - a)) ≤ c⁻¹ := by
  rw [show ∫ t in a..b, Real.exp (-c * (t - a)) = ∫ r in (0 : ℝ)..(b - a), Real.exp (-c * r) by
    simpa only [sub_self] using
      intervalIntegral.integral_comp_sub_right (fun r ↦ Real.exp (-c * r)) a (a := a) (b := b),
    inv_eq_one_div, le_div_iff₀' hc, ← intervalIntegral.integral_const_mul]
  exact integral_exp_decay_le_local c (b - a)

private lemma memLp_two_Ioc_of_continuous {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (Set.Ioc a b)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (((by fun_prop : Continuous fun s ↦ ‖f s‖ ^ 2).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)

private lemma sq_integral_norm_le_len_mul_sq {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (hab : a ≤ b) {φ : ℝ → E} (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc a b)))
    (hφ_sq : Integrable (fun s ↦ ‖φ s‖ ^ 2) (volume.restrict (Set.Ioc a b))) :
    (∫ s in a..b, ‖φ s‖) ^ 2 ≤ (b - a) * ∫ s in a..b, ‖φ s‖ ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hc := sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ) (μ := μ))
    ((memLp_two_iff_integrable_sq_norm hφ_meas.norm).mpr (hφ_sq.congr (.of_forall fun _ ↦ by simp)))
  rw [show ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μ = b - a by simp [μ, Measure.real, Real.volume_Ioc, hab]] at hc
  simpa only [one_mul, intervalIntegral.integral_of_le hab] using hc

private lemma continuous_lowerOrder_comp {k : ℕ} {f : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)}
    (hf : Continuous f) : Continuous fun s ↦ Wkp.lowerOrder k (f s) := by
  simpa only [Function.comp_def, ← Wkp.lowerOrderL_apply] using
    (Wkp.lowerOrderL k).continuous.comp hf

private lemma tendsto_sum_zero {ι α : Type*} {l : Filter ι} {s : Finset α} {f : α → ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) : Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma pow_two_pi_nonneg (ξ : ℝ) (j : ℕ) : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by
  rw [pow_mul]; positivity

private lemma restrict_Ioc_le {τ t T : ℝ} (ht : t ≤ T) :
    volume.restrict (Set.Ioc τ t) ≤ volume.restrict (Set.Ioc τ T) :=
  Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl

private lemma set_Ioc_inter_Iic {τ T t : ℝ} (ht : t ∈ Set.Ioc τ T) :
    Set.Ioc τ T ∩ Set.Iic t = Set.Ioc τ t := by
  ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩

private lemma integral_sq_mono_right {E : Type*} [NormedAddCommGroup E] {τ t T : ℝ}
    (ht : t ∈ Set.Icc τ T) {φ : ℝ → E} (hφ : IntervalIntegrable (fun s ↦ ‖φ s‖ ^ 2) volume τ T) :
    ∫ s in τ..t, ‖φ s‖ ^ 2 ≤ ∫ s in τ..T, ‖φ s‖ ^ 2 := by
  have hτT : τ ≤ T := ht.1.trans ht.2
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hτT]
  exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hφ)
    (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))

private lemma aestronglyMeasurable_causal_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ T : ℝ} {K : ℝ → ℝ → E}
    (hK : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2)
      ((volume.restrict (Set.Ioc τ T)).prod (volume.restrict (Set.Ioc τ T)))) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ s in τ..t, K t s) (volume.restrict (Set.Ioc τ T)) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  let L : ℝ × ℝ → E := ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator fun p ↦ K p.1 p.2
  refine (hK.indicator (measurableSet_le continuous_snd.measurable
    continuous_fst.measurable)).integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [show ∫ s : ℝ, L (t, s) ∂μ = ∫ s in Set.Ioc τ T, (Set.Iic t).indicator (K t) s from
      integral_congr_ae (.of_forall fun s ↦ by simp [L, Set.indicator, Set.mem_Iic]),
    setIntegral_indicator measurableSet_Iic, set_Ioc_inter_Iic ht,
    intervalIntegral.integral_of_le ht.1.le]

private lemma integrable_semigroup_mul_norm {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (δ : ℝ) {τ t : ℝ} (ξ : ℝ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc τ t)))
    (hf_int : Integrable (fun s ↦ ‖f s‖) (volume.restrict (Set.Ioc τ t))) :
    Integrable (fun s ↦ ‖pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖)
      (volume.restrict (Set.Ioc τ t)) := by
  refine hf_int.mono' ((((continuous_pseudoParabolicSemigroupSymbol hα β γ δ).comp
    ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable.mul
      hf_meas).norm) (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ (t - s) ξ)

private lemma helmholtzResolvent1D_sq_bound {α : ℝ} (hα : 0 < α) (k : ℕ) {τ T : ℝ} (hτT : τ ≤ T)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T) :
    IntervalIntegrable (fun s ↦ ‖helmholtzResolvent1D α hα k (G s)‖ ^ 2) volume τ T ∧
      ∫ s in τ..T, ‖helmholtzResolvent1D α hα k (G s)‖ ^ 2 ≤
        (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) ^ 2 * ∫ s in τ..T, ‖G s‖ ^ 2 := by
  set C_R : ℝ := max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)
  have hpt (s : ℝ) : ‖helmholtzResolvent1D α hα k (G s)‖ ^ 2 ≤ C_R ^ 2 * ‖G s‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((helmholtzResolvent1D α hα k).le_opNorm (G s)).trans
      (mul_le_mul_of_nonneg_right (opNorm_helmholtzResolvent1D_le α hα k) (norm_nonneg _))) 2
  have hH_sq : IntervalIntegrable (fun s ↦ ‖helmholtzResolvent1D α hα k (G s)‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hG_sq).const_mul (C_R ^ 2)).mono'
        (((helmholtzResolvent1D α hα k).continuous.comp_aestronglyMeasurable hG_meas).norm.pow 2)
        (.of_forall fun s ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt s))
  refine ⟨hH_sq, ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hτT hH_sq (hG_sq.const_mul (C_R ^ 2)) fun s _ ↦ hpt s

/-! ### 1. Joint Space-Time Fourier Representation of `L²(τ, T; W^{m,2}(ℝ))` Functions -/

/-- Constructs a jointly strongly measurable space-time Fourier representative `F : ℝ × ℝ → ℂ`
whose `s`-slices agree a.e. with `wkpFourier1D m (H s)` for a.e. `s ∈ (τ, T]`. -/
private lemma exists_joint_fourier_rep_base {m : ℕ} {τ T : ℝ} (hτT : τ ≤ T)
    {H : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioc τ T)))
    (hH_sq : IntervalIntegrable (fun s ↦ ‖H s‖ ^ 2) volume τ T) :
    ∃ F : ℝ × ℝ → ℂ, StronglyMeasurable F ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioc τ T)),
        (fun ξ : ℝ ↦ F (s, ξ)) =ᵐ[volume] wkpFourier1D m (H s) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hH_mem2 : MemLp H 2 μ := (memLp_two_iff_integrable_sq_norm hH_meas).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hH_sq)
  choose g hg_lt hg_mem using fun n : ℕ ↦ hH_mem2.exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)).ne'
  let Fn : ℕ → ℝ × ℝ → ℂ := fun n p ↦ wkpFourier1D m (g n p.1) p.2
  have hFn_meas (n : ℕ) : AEStronglyMeasurable (Fn n) (μ.prod volume) := by
    have heq : Fn n = fun p : ℝ × ℝ ↦ ∑ v ∈ (g n).range,
        ((g n ⁻¹' {v}) ×ˢ (Set.univ : Set ℝ)).indicator
          (fun q : ℝ × ℝ ↦ wkpFourier1D m v q.2) p := by
      ext ⟨s, ξ⟩; rw [Finset.sum_eq_single (g n s)]
      · simp [Fn]
      · intro v _ hv; simp [Ne.symm hv]
      · intro hnot; exact absurd ((g n).mem_range_self s) hnot
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦
      ((Lp.aestronglyMeasurable (wkpFourier1D m v)).comp_snd).indicator
        (((g n).measurableSet_preimage {v}).prod MeasurableSet.univ)
  have hFn_mem (n : ℕ) : MemLp (Fn n) 2 (μ.prod volume) := by
    rw [memLp_two_iff_integrable_sq_norm (hFn_meas n)]
    have hFn2_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖Fn n p‖ ^ 2) (μ.prod volume) :=
      (hFn_meas n).norm.pow 2
    rw [integrable_prod_iff hFn2_meas]
    refine ⟨.of_forall fun s ↦ (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (wkpFourier1D m (g n s)))).mp (Lp.memLp _), ?_⟩
    refine ((memLp_two_iff_integrable_sq_norm (hg_mem n).aestronglyMeasurable).mp
      (hg_mem n)).mono' hFn2_meas.norm.integral_prod_right' (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))]
    dsimp only [Fn]; rw [Lp.integral_norm_sq_eq_norm_sq, norm_wkpFourier1D, norm_wkpValue1D]
    exact pow_le_pow_left₀ (norm_nonneg _) (Wkp.norm_value_le m (g n s)) 2
  have hnorm_diff (n k : ℕ) : ‖(hFn_mem n).toLp (Fn n) - (hFn_mem k).toLp (Fn k)‖ ≤
      ‖(hg_mem n).toLp (g n) - (hg_mem k).toLp (g k)‖ := by
    have hsub_mem : MemLp (fun s ↦ g n s - g k s) 2 μ := (hg_mem n).sub (hg_mem k)
    have hprod_sub : Integrable (fun p : ℝ × ℝ ↦ ‖Fn n p - Fn k p‖ ^ 2) (μ.prod volume) :=
      (memLp_two_iff_integrable_sq_norm ((hFn_meas n).sub (hFn_meas k))).mp
        ((hFn_mem n).sub (hFn_mem k))
    have hsq : ‖(hFn_mem n).toLp (Fn n) - (hFn_mem k).toLp (Fn k)‖ ^ 2 ≤
        ‖(hg_mem n).toLp (g n) - (hg_mem k).toLp (g k)‖ ^ 2 := by
      have hlhs : ∫ p : ℝ × ℝ, ‖((hFn_mem n).toLp (Fn n) - (hFn_mem k).toLp (Fn k)) p‖ ^ 2
          ∂(μ.prod volume) = ∫ s, (∫ ξ, ‖Fn n (s, ξ) - Fn k (s, ξ)‖ ^ 2) ∂μ := by
        rw [← integral_prod _ hprod_sub]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hFn_mem n).toLp (Fn n)) ((hFn_mem k).toLp (Fn k)),
          (hFn_mem n).coeFn_toLp, (hFn_mem k).coeFn_toLp] with p h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hrhs : ∫ s, ‖((hg_mem n).toLp (g n) - (hg_mem k).toLp (g k)) s‖ ^ 2 ∂μ =
          ∫ s, ‖g n s - g k s‖ ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hg_mem n).toLp (g n)) ((hg_mem k).toLp (g k)),
          (hg_mem n).coeFn_toLp, (hg_mem k).coeFn_toLp] with s h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, hlhs, hrhs]
      refine integral_mono_ae hprod_sub.integral_prod_left
        ((memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem)
        (.of_forall fun s ↦ ?_)
      dsimp only
      have hFsub : ∫ ξ, ‖Fn n (s, ξ) - Fn k (s, ξ)‖ ^ 2 = ‖wkpFourier1D m (g n s - g k s)‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, map_sub]
        refine integral_congr_ae ((Lp.coeFn_sub (wkpFourier1D m (g n s))
          (wkpFourier1D m (g k s))).mono fun ξ hξ ↦ ?_)
        dsimp only [Fn]; rw [hξ, Pi.sub_apply]
      rw [hFsub, norm_wkpFourier1D, norm_wkpValue1D]
      exact pow_le_pow_left₀ (norm_nonneg _) (Wkp.norm_value_le m _) 2
    nlinarith [norm_nonneg ((hFn_mem n).toLp (Fn n) - (hFn_mem k).toLp (Fn k)),
      norm_nonneg ((hg_mem n).toLp (g n) - (hg_mem k).toLp (g k))]
  have hgn_tendsto_H : Tendsto (fun n ↦ (hg_mem n).toLp (g n)) atTop (𝓝 (hH_mem2.toLp H)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, ← MemLp.toLp_sub hH_mem2 (hg_mem n), Lp.norm_toLp]
    have hle := ENNReal.toReal_mono (by finiteness) (hg_lt n).le
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle.trans_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN)
  have hcauchy : CauchySeq (fun n ↦ (hFn_mem n).toLp (Fn n)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hgn_tendsto_H.cauchySeq ε hε
    exact ⟨N, fun n hn k hk ↦ (dist_eq_norm _ _).trans_lt
      ((hnorm_diff n k).trans_lt (by simpa [dist_eq_norm] using hN n hn k hk))⟩
  obtain ⟨F_lp, hF_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  let F : ℝ × ℝ → ℂ := (Lp.aestronglyMeasurable F_lp).mk F_lp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF_tendsto).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hgn_tendsto_H.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let σ : ℕ → ℕ := φ ∘ ψ
  have hF_ae_prod : ∀ᵐ p ∂(μ.prod volume), Tendsto (fun n ↦ Fn (σ n) p) atTop (𝓝 (F p)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr fun n ↦ (hFn_mem (σ n)).coeFn_toLp,
      (Lp.aestronglyMeasurable F_lp).ae_eq_mk] with p hp hcp hFeq
    rw [hFeq] at hp; exact (hp.comp hψ_mono.tendsto_atTop).congr fun n ↦ hcp n
  have hg_ae_s : ∀ᵐ s ∂μ, Tendsto (fun n ↦ g (σ n) s) atTop (𝓝 (H s)) := by
    filter_upwards [hψ_ae, hH_mem2.coeFn_toLp,
      ae_all_iff.mpr fun n ↦ (hg_mem (σ n)).coeFn_toLp] with s hs hHs hcs
    rw [hHs] at hs; exact hs.congr fun n ↦ hcs n
  refine ⟨F, (Lp.aestronglyMeasurable F_lp).stronglyMeasurable_mk, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hF_ae_prod, hg_ae_s] with s hs_F hs_g
  obtain ⟨η, hη_mono, hη_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((wkpFourier1D m).continuous.tendsto (H s)).comp hs_g)).exists_seq_tendsto_ae
  filter_upwards [hs_F, hη_ae] with ξ hξ1 hξ2
  exact tendsto_nhds_unique (hξ1.comp hη_mono.tendsto_atTop) hξ2

/-- Jointly strongly measurable space-time Fourier representative `Ĥ(s, ξ)` of
`H ∈ L²(τ, T; W^{m,2}(ℝ))` with weighted `L²((τ, T] × ℝ)` integrability and Plancherel identity. -/
private theorem exists_joint_fourier_rep {m : ℕ} {τ T : ℝ} (hτT : τ ≤ T)
    {H : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioc τ T)))
    (hH_sq : IntervalIntegrable (fun s ↦ ‖H s‖ ^ 2) volume τ T) :
    ∃ F : ℝ × ℝ → ℂ, StronglyMeasurable F ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc τ T)),
        (fun ξ : ℝ ↦ F (s, ξ)) =ᵐ[volume] wkpFourier1D m (H s)) ∧
      (∀ j : Fin (m + 1),
        Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2) ^ (2 * j.1) * ‖F p‖ ^ 2)
          ((volume.restrict (Set.Ioc τ T)).prod volume)) ∧
      (∑ j : Fin (m + 1), ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * j.1) * ‖F p‖ ^ 2
          ∂((volume.restrict (Set.Ioc τ T)).prod volume) = ∫ s in τ..T, ‖H s‖ ^ 2) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  obtain ⟨F, hF_sm, hsec_eq⟩ := exists_joint_fourier_rep_base hτT hH_meas hH_sq
  have hmeas_j (j : Fin (m + 1)) : Integrable
      (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2) ^ (2 * j.1) * ‖F p‖ ^ 2) (μ.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2) ^ (2 * j.1) * ‖F p‖ ^ 2) (μ.prod volume) :=
      ((continuous_const.mul continuous_snd).pow _).aestronglyMeasurable.mul
        (hF_sm.aestronglyMeasurable.norm.pow 2)
    rw [integrable_prod_iff hm]
    refine ⟨hsec_eq.mono fun s hs ↦
        (integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.2) (H s)).congr
          (hs.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ]), ?_⟩
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hH_sq).mono'
      (hm.norm.integral_prod_right') (hsec_eq.mono fun s hs ↦ ?_)
    have hcongr : ∫ ξ : ℝ, ‖(2 * Real.pi * ξ) ^ (2 * j.1) * ‖F (s, ξ)‖ ^ 2‖ =
        ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j.1) * ‖wkpFourier1D m (H s) ξ‖ ^ 2 :=
      integral_congr_ae (hs.mono fun ξ hξ ↦ by
        dsimp only at hξ ⊢
        rw [hξ, Real.norm_of_nonneg (mul_nonneg (pow_two_pi_nonneg ξ j.1) (sq_nonneg _))])
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hcongr,
      ← norm_sq_wkpIterDeriv1D_eq_integral j.1 m (Nat.lt_succ_iff.mp j.2) (H s)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_wkpIterDeriv1D_le j.1 m (Nat.lt_succ_iff.mp j.2) (H s)) 2
  refine ⟨F, hF_sm, hsec_eq, hmeas_j, ?_⟩
  rw [Finset.sum_congr rfl fun j _ ↦ integral_prod _ (hmeas_j j),
    ← integral_finsetSum _ fun j _ ↦ (hmeas_j j).integral_prod_left,
    intervalIntegral.integral_of_le hτT]
  refine integral_congr_ae (hsec_eq.mono fun s hs ↦ ?_)
  dsimp only; rw [norm_sq_wkp_eq_sum_integral_fourier m (H s)]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_congr_ae (hs.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])

/-- Pointwise Fourier transform of the Duhamel integral `W(t) = ∫ s in τ..t, S(t - s) (H s)`. -/
private theorem wkpFourier1D_integral_semigroup_ae {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (δ : ℝ) {m : ℕ} {τ t : ℝ} (ht : τ ≤ t)
    {H : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioc τ t)))
    (hH_sq : IntervalIntegrable (fun s ↦ ‖H s‖ ^ 2) volume τ t) {F : ℝ × ℝ → ℂ}
    (hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioc τ t)).prod volume))
    (hF_sec : ∀ᵐ s ∂(volume.restrict (Set.Ioc τ t)),
      (fun ξ : ℝ ↦ F (s, ξ)) =ᵐ[volume] wkpFourier1D m (H s))
    (hF_sq : Integrable (fun p : ℝ × ℝ ↦ ‖F p‖ ^ 2) ((volume.restrict (Set.Ioc τ t)).prod volume)) :
    (wkpFourier1D m (∫ s in τ..t,
        pseudoParabolicSemigroup1D α hα β hβ γ hγ δ m (t - s) (H s)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * F (s, ξ) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ t)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hS_int : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ m (t - s) (H s)) volume τ t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (intervalIntegrable_of_sq_intervalIntegrable ht hH_meas hH_sq)).norm.mono'
        (aestronglyMeasurable_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ m t hH_meas)
        (.of_forall fun s ↦ norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ m (t - s) (H s)))
  let K : ℝ × ℝ → ℂ := fun p ↦ pseudoParabolicSemigroupSymbol α β γ δ (t - p.1) p.2 * F p
  have hK_meas : AEStronglyMeasurable K (μ.prod volume) :=
    ((continuous_pseudoParabolicSemigroupSymbol hα β γ δ).comp
      ((continuous_const.sub continuous_fst).prodMk
        continuous_snd)).aestronglyMeasurable.mul hF_meas
  have hK_int_set : ∀ (A : Set ℝ), MeasurableSet A → volume A < (∞ : ℝ≥0∞) →
      Integrable K (μ.prod (volume.restrict A)) := fun A _ hAfin ↦ by
    have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hAfin⟩
    have hKm := hK_meas.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
    refine memLp_one_iff_integrable.mp
      (((memLp_two_iff_integrable_sq_norm hKm).mpr ?_).mono_exponent one_le_two)
    refine (hF_sq.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).mono'
      (hKm.norm.pow 2) (.of_forall fun p ↦ ?_)
    dsimp only [K]; rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h1 : ‖pseudoParabolicSemigroupSymbol α β γ δ (t - p.1) p.2‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _)
        (norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ (t - p.1) p.2) 2
    nlinarith [sq_nonneg ‖F p‖]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ hAfin ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hAfin⟩
      exact ((Lp.memLp _).restrict A).integrable one_le_two)
    (fun A hA hAfin ↦ (hK_int_set A hA hAfin).integral_prod_right.congr
      (.of_forall fun _ ↦ by dsimp only [K]; rw [intervalIntegral.integral_of_le ht]))
    (fun A hA hAfin ↦ ?_)
  set S := Set.setIntegralLp (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := 2) (μ := volume) A hAfin
  calc ∫ ξ in A, wkpFourier1D m (∫ s in τ..t,
          pseudoParabolicSemigroup1D α hα β hβ γ hγ δ m (t - s) (H s)) ξ
      = S (wkpFourier1D m (∫ s in τ..t,
          pseudoParabolicSemigroup1D α hα β hβ γ hγ δ m (t - s) (H s))) :=
        (Set.setIntegralLp_apply (𝕜 := ℝ) A hAfin _).symm
    _ = ∫ s in τ..t, ∫ ξ in A,
          wkpFourier1D m (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ m (t - s) (H s)) ξ := by
        rw [← ContinuousLinearMap.comp_apply S (wkpFourier1D m),
          ← (S.comp (wkpFourier1D m)).intervalIntegral_comp_comm hS_int]
        exact intervalIntegral.integral_congr fun _ _ ↦ Set.setIntegralLp_apply (𝕜 := ℝ) A hAfin _
    _ = ∫ s, (∫ ξ in A, K (s, ξ)) ∂μ := by
        rw [intervalIntegral.integral_of_le ht]
        refine integral_congr_ae (hF_sec.mono fun s hs ↦ integral_congr_ae (ae_restrict_of_ae ?_))
        filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ m
            (t - s) (H s), hs] with ξ h1 h2
        dsimp only [K] at h2 ⊢; rw [h1, ← h2]
    _ = ∫ ξ in A, ∫ s, K (s, ξ) ∂μ := integral_integral_swap (hK_int_set A hA hAfin)
    _ = ∫ ξ in A, ∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * F (s, ξ) :=
        integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only [K]; rw [intervalIntegral.integral_of_le ht])

/-! ### 2. Parabolic `W^{k+3,2}(ℝ)` Smoothing Lift and Uniform Energy Bound for `γ > 0` -/

section ParabolicDuhamel

variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β) (γ : ℝ) (hγ : 0 < γ) (δ : ℝ)

private lemma pointwise_duhamel_sq_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (δ : ℝ) {τ t : ℝ} (ht : τ ≤ t) (ξ : ℝ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc τ t)))
    (hf_sq : Integrable (fun s ↦ ‖f s‖ ^ 2) (volume.restrict (Set.Ioc τ t))) :
    (1 + (2 * Real.pi * ξ) ^ 2) *
        ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2 ≤
      (2 * (t - τ) + (1 + α) / (2 * γ)) * ∫ s in τ..t, ‖f s‖ ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ t)
  have hf_mem2 : MemLp (fun s ↦ ‖f s‖) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hf_meas.norm).mpr (hf_sq.congr (.of_forall fun _ ↦ by simp))
  let e : ℝ → ℝ := fun s ↦ ‖pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ‖
  have he_cont : Continuous e := ((continuous_pseudoParabolicSemigroupSymbol hα β γ δ).comp
    ((continuous_const.sub continuous_id).prodMk continuous_const)).norm
  have hnorm_le : ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ≤
      ∫ s, e s * ‖f s‖ ∂μ := by
    rw [intervalIntegral.integral_of_le ht]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun s ↦ norm_mul _ _))
  have hsq_le : ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2 ≤
      (∫ s in τ..t, e s ^ 2) * ∫ s in τ..t, ‖f s‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      ((sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_two_Ioc_of_continuous he_cont) hf_mem2).trans_eq ?_)
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have he1 : ∫ s in τ..t, e s ^ 2 ≤ t - τ := by
    have h1i : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume τ t :=
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable τ t
    have hbd : ∀ s ∈ Set.Icc τ t, e s ^ 2 ≤ 1 := fun s _ ↦ by
      dsimp only [e]
      nlinarith [norm_nonneg (pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ),
        norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ.le δ (t - s) ξ]
    simpa using intervalIntegral.integral_mono_on ht ((he_cont.pow 2).intervalIntegrable τ t) h1i
      hbd
  have hfac : (1 + (2 * Real.pi * ξ) ^ 2) * ∫ s in τ..t, e s ^ 2 ≤
      2 * (t - τ) + (1 + α) / (2 * γ) := by
    rcases le_or_gt ((2 * Real.pi * ξ) ^ 2) 1 with hle | hgt
    · nlinarith [intervalIntegral.integral_nonneg (μ := volume) ht fun s _ ↦ sq_nonneg (e s),
        show 0 ≤ (1 + α) / (2 * γ) by positivity]
    · set c : ℝ := 2 * (γ / (1 + α)) * (2 * Real.pi * ξ) ^ 2
      have hre := re_pseudoParabolicSymbol_ge_of_one_le_local hα hβ hγ δ ξ hgt.le
      have he_exp : ∫ s in τ..t, e s ^ 2 ≤ ∫ s in τ..t, Real.exp (-c * (t - s)) := by
        refine intervalIntegral.integral_mono_on ht ((he_cont.pow 2).intervalIntegrable τ t)
          ((by fun_prop : Continuous fun s ↦ Real.exp (-c * (t - s))).intervalIntegrable τ t)
          fun s hs ↦ ?_
        dsimp only [e]
        rw [norm_pseudoParabolicSemigroupSymbol, max_eq_left (sub_nonneg.mpr hs.2),
          ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hcast : (2 : ℕ) * (-(t - s) * (pseudoParabolicSymbol α β γ δ ξ).re) =
            -2 * (pseudoParabolicSymbol α β γ δ ξ).re * (t - s) := by push_cast; ring
        rw [hcast]; dsimp only [c]; nlinarith [sub_nonneg.mpr hs.2]
      have hω_prod : (2 * Real.pi * ξ) ^ 2 * ∫ s in τ..t, e s ^ 2 ≤ (1 + α) / (2 * γ) := by
        refine (mul_le_mul_of_nonneg_left
          (he_exp.trans (integral_exp_neg_sub_le_inv (by positivity : 0 < c) τ t))
          (sq_nonneg (2 * Real.pi * ξ))).trans_eq ?_
        dsimp only [c]; have hξ0 : ξ ≠ 0 := by intro h0; subst h0; norm_num at hgt
        field_simp [hγ.ne', (by positivity : (1 + α) ≠ 0), Real.pi_ne_zero, hξ0]
      linarith [sub_nonneg.mpr ht]
  calc (1 + (2 * Real.pi * ξ) ^ 2) *
          ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2
      ≤ (1 + (2 * Real.pi * ξ) ^ 2) * ((∫ s in τ..t, e s ^ 2) * ∫ s in τ..t, ‖f s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = ((1 + (2 * Real.pi * ξ) ^ 2) * ∫ s in τ..t, e s ^ 2) * ∫ s in τ..t, ‖f s‖ ^ 2 := by ring
    _ ≤ (2 * (t - τ) + (1 + α) / (2 * γ)) * ∫ s in τ..t, ‖f s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfac
          (intervalIntegral.integral_nonneg (μ := volume) ht fun _ _ ↦ sq_nonneg _)

/-- Existence and uniqueness of the `W^{m+1,2}(ℝ)` lift of `∫ s in τ..t, S(t - s) (H s)` for
`H ∈ L²(τ, t; W^{m,2}(ℝ))` when `γ > 0`, with explicit norm-squared bound. -/
private theorem exists_duhamel_lift_of_memLp {m : ℕ} {τ t : ℝ} (ht : τ ≤ t)
    {H : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioc τ t)))
    (hH_sq : IntervalIntegrable (fun s ↦ ‖H s‖ ^ 2) volume τ t) :
    ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 (m + 1),
      Wkp.lowerOrder m u =
        ∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ m (t - s) (H s) ∧
      ‖u‖ ^ 2 ≤ 2 * (2 * (t - τ) + (1 + α) / (2 * γ)) * ∫ s in τ..t, ‖H s‖ ^ 2 := by
  set W : Wkp (volume : Measure ℝ) ⊤ 2 m :=
    ∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ m (t - s) (H s)
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ t)
  obtain ⟨F, hF_sm, hF_sec, hF_int, hF_sum⟩ := exists_joint_fourier_rep ht hH_meas hH_sq
  have hF_meas : AEStronglyMeasurable F (μ.prod volume) := hF_sm.aestronglyMeasurable
  have hF_sq : Integrable (fun p : ℝ × ℝ ↦ ‖F p‖ ^ 2) (μ.prod volume) := by
    simpa using hF_int ⟨0, Nat.zero_lt_succ m⟩
  have hW_fourier :=
    wkpFourier1D_integral_semigroup_ae hα hβ hγ.le δ ht hH_meas hH_sq hF_meas hF_sec hF_sq
  have hFm := hF_int ⟨m, Nat.lt_succ_self m⟩
  have hrhs_int := hFm.integral_prod_right.const_mul (2 * (t - τ) + (1 + α) / (2 * γ))
  have hpt : ∀ᵐ ξ ∂volume, (2 * Real.pi * ξ) ^ (2 * (m + 1)) * ‖wkpFourier1D m W ξ‖ ^ 2 ≤
      (2 * (t - τ) + (1 + α) / (2 * γ)) *
        ∫ s : ℝ, (2 * Real.pi * ξ) ^ (2 * m) * ‖F (s, ξ)‖ ^ 2 ∂μ := by
    filter_upwards [hW_fourier, hF_meas.prodMk_right,
      (integrable_prod_iff' (hF_meas.norm.pow 2)).mp hF_sq |>.1] with ξ hξ hmξ hsqξ
    have hpw := pointwise_duhamel_sq_le hα hβ hγ δ ht ξ hmξ hsqξ
    rw [hξ, show (2 * Real.pi * ξ) ^ (2 * (m + 1)) =
      (2 * Real.pi * ξ) ^ (2 * m) * (2 * Real.pi * ξ) ^ 2 by
        rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega],
      integral_const_mul, ← intervalIntegral.integral_of_le ht]
    have hle1 : (2 * Real.pi * ξ) ^ 2 *
          ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * F (s, ξ)‖ ^ 2 ≤
        (1 + (2 * Real.pi * ξ) ^ 2) *
          ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * F (s, ξ)‖ ^ 2 := by
      nlinarith [sq_nonneg
        ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * F (s, ξ)‖]
    linarith [mul_le_mul_of_nonneg_left (hle1.trans hpw) (pow_two_pi_nonneg ξ m)]
  have hint_top : Integrable
      (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * (m + 1)) * ‖wkpFourier1D m W ξ‖ ^ 2) volume :=
    hrhs_int.mono' (((continuous_const.mul continuous_id).pow _).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)) (hpt.mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_two_pi_nonneg ξ (m + 1)) (sq_nonneg _))]
        exact hξ)
  have hdom_top_le : ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * (m + 1)) * ‖wkpFourier1D m W ξ‖ ^ 2 ≤
      (2 * (t - τ) + (1 + α) / (2 * γ)) *
        ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * m) * ‖F p‖ ^ 2 ∂(μ.prod volume) :=
    (integral_mono_ae hint_top hrhs_int hpt).trans_eq
      (by rw [integral_const_mul, integral_prod_symm _ hFm])
  have hall : ∀ j ≤ m + 1, Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) *
      ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpValue1D m W)) ξ‖ ^ 2) volume := by
    intro j hj; rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have h := integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp hlt) W
      rwa [wkpFourier1D_def] at h
    · rwa [wkpFourier1D_def] at hint_top
  obtain ⟨u, hu_val, _⟩ :=
    existsUnique_wkp_of_forall_integrable_fourier (m + 1) (wkpValue1D m W) hall
  have hu_low : Wkp.lowerOrder m u = W :=
    wkpValue1D_injective m (by rw [wkpValue1D_lowerOrder, hu_val])
  have hnorm_W_sq : ‖W‖ ^ 2 ≤ (t - τ) * ∫ s in τ..t, ‖H s‖ ^ 2 := by
    have hW_le : ‖W‖ ≤ ∫ s in τ..t, ‖H s‖ := intervalIntegral.norm_integral_le_of_norm_le ht
      (.of_forall fun s _ ↦ norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ.le δ m (t - s) (H s))
      (intervalIntegrable_of_sq_intervalIntegrable ht hH_meas hH_sq).norm
    exact (pow_le_pow_left₀ (norm_nonneg _) hW_le 2).trans
      (sq_integral_norm_le_len_mul_sq ht hH_meas
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hH_sq))
  have hFm_le : ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * m) * ‖F p‖ ^ 2 ∂(μ.prod volume) ≤
      ∫ s in τ..t, ‖H s‖ ^ 2 := by
    rw [← hF_sum]
    exact Finset.single_le_sum
      (f := fun j : Fin (m + 1) ↦
        ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * j.1) * ‖F p‖ ^ 2 ∂(μ.prod volume))
      (fun j _ ↦ integral_nonneg fun p : ℝ × ℝ ↦
        mul_nonneg (pow_two_pi_nonneg p.2 j.1) (sq_nonneg _))
      (Finset.mem_univ ⟨m, Nat.lt_succ_self m⟩)
  refine ⟨u, hu_low, ?_⟩
  rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m u, hu_low,
    ← norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient m u,
    norm_sq_wkpIterDeriv1D_eq_integral (m + 1) (m + 1) le_rfl u,
    show wkpFourier1D (m + 1) u = wkpFourier1D m W by rw [← wkpFourier1D_lowerOrder, hu_low]]
  have htop_le := hdom_top_le.trans (mul_le_mul_of_nonneg_left hFm_le
    (by have := sub_nonneg.mpr ht; positivity))
  nlinarith [sub_nonneg.mpr ht,
    intervalIntegral.integral_nonneg (μ := volume) ht fun s _ ↦ sq_nonneg ‖H s‖,
    show 0 ≤ (1 + α) / (2 * γ) by positivity]

/-- **Parabolic smooth lift of the pseudo-parabolic Duhamel integral** in `W^{k+3,2}(ℝ)` when
`γ > 0`: for `τ ≤ t` and `G ∈ L²(τ, t; W^{k,2}(ℝ))`, returns the unique `W^{k+3,2}(ℝ)` element
whose order-`k+2` projection equals `pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ k τ t G`
(and returns `0` outside that regime). -/
def pseudoParabolicDuhamel1DSmooth (k : ℕ) (τ t : ℝ)
    (G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k) : Wkp (volume : Measure ℝ) ⊤ 2 (k + 3) := by
  classical
  exact if h : ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 3),
      Wkp.lowerOrder (k + 2) u = pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ k τ t G then
    h.choose else 0

private lemma lowerOrder_injective (m : ℕ) :
    Function.Injective (Wkp.lowerOrder (mu := (volume : Measure ℝ)) (Omega := ⊤) (p := 2) m) :=
  fun _ _ h ↦ wkpValue1D_injective (m + 1) (by
    rw [← wkpValue1D_lowerOrder, ← wkpValue1D_lowerOrder, h])

private theorem pseudoParabolicDuhamel1DSmooth_eq_of_lowerOrder (k : ℕ) (τ t : ℝ)
    (G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 3))
    (hu : Wkp.lowerOrder (k + 2) u = pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ k τ t G) :
    pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G = u := by
  classical
  have hex : ∃ v : Wkp (volume : Measure ℝ) ⊤ 2 (k + 3),
      Wkp.lowerOrder (k + 2) v = pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ k τ t G := ⟨u, hu⟩
  simp only [pseudoParabolicDuhamel1DSmooth, hex, ↓reduceDIte]
  exact lowerOrder_injective (k + 2) (hex.choose_spec.trans hu.symm)

/-- Order-lowering compatibility: for `τ ≤ t` and `G ∈ L²(τ, t; W^{k,2}(ℝ))`,
`Wkp.lowerOrder (k + 2) (pseudoParabolicDuhamel1DSmooth ... τ t G)` agrees with
`pseudoParabolicDuhamel1D ... τ t G`. -/
theorem lowerOrder_pseudoParabolicDuhamel1DSmooth (k : ℕ) {τ t : ℝ} (ht : τ ≤ t)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ t)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ t) :
    Wkp.lowerOrder (k + 2) (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G) =
      pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ k τ t G := by
  have hH_meas := (helmholtzResolvent1D α hα k).continuous.comp_aestronglyMeasurable hG_meas
  obtain ⟨u, hu_low, _⟩ := exists_duhamel_lift_of_memLp α hα β hβ γ hγ δ ht hH_meas
    (helmholtzResolvent1D_sq_bound hα k ht hG_meas hG_sq).1
  have hu_eq : Wkp.lowerOrder (k + 2) u = pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ k τ t G := by
    rw [pseudoParabolicDuhamel1D_def]; exact hu_low
  rw [pseudoParabolicDuhamel1DSmooth_eq_of_lowerOrder α hα β hβ γ hγ δ k τ t G u hu_eq, hu_eq]

/-- Initial vanishing: `pseudoParabolicDuhamel1DSmooth ... τ τ G = 0`. -/
@[simp]
theorem pseudoParabolicDuhamel1DSmooth_self (k : ℕ) (τ : ℝ)
    (G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ τ G = 0 :=
  pseudoParabolicDuhamel1DSmooth_eq_of_lowerOrder α hα β hβ γ hγ δ k τ τ G 0 (by
    rw [pseudoParabolicDuhamel1D_self, ← Wkp.lowerOrderL_apply, map_zero])

/-- Linearity under differences: for `τ ≤ t` and `G₁, G₂ ∈ L²(τ, t; W^{k,2}(ℝ))`,
`W_smooth(G₁) - W_smooth(G₂) = W_smooth(G₁ - G₂)`. -/
theorem pseudoParabolicDuhamel1DSmooth_sub (k : ℕ) {τ t : ℝ} (ht : τ ≤ t)
    {G₁ G₂ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG₁_meas : AEStronglyMeasurable G₁ (volume.restrict (Set.Ioc τ t)))
    (hG₁_sq : IntervalIntegrable (fun s ↦ ‖G₁ s‖ ^ 2) volume τ t)
    (hG₂_meas : AEStronglyMeasurable G₂ (volume.restrict (Set.Ioc τ t)))
    (hG₂_sq : IntervalIntegrable (fun s ↦ ‖G₂ s‖ ^ 2) volume τ t) :
    pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G₁ -
        pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G₂ =
      pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t (fun s ↦ G₁ s - G₂ s) := by
  symm; refine pseudoParabolicDuhamel1DSmooth_eq_of_lowerOrder α hα β hβ γ hγ δ k τ t _ _ ?_
  rw [← Wkp.lowerOrderL_apply, map_sub, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
    lowerOrder_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k ht hG₁_meas hG₁_sq,
    lowerOrder_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k ht hG₂_meas hG₂_sq]
  exact pseudoParabolicDuhamel1D_sub α hα β hβ γ hγ.le δ k τ t G₁ G₂
    (intervalIntegrable_pseudoParabolicDuhamel1D_integrand α hα β hβ γ hγ.le δ k ht hG₁_meas
      (intervalIntegrable_of_sq_intervalIntegrable ht hG₁_meas hG₁_sq).norm)
    (intervalIntegrable_pseudoParabolicDuhamel1D_integrand α hα β hβ γ hγ.le δ k ht hG₂_meas
      (intervalIntegrable_of_sq_intervalIntegrable ht hG₂_meas hG₂_sq).norm)

/-- **Explicit parabolic `W^{k+3,2}(ℝ)` Duhamel estimate when `γ > 0`**:
for `τ ≤ t` and `G ∈ L²(τ, t; W^{k,2}(ℝ))`,
`‖W(t)‖_{W^{k+3,2}} ≤ √2 * (max 1 α⁻¹ * √((k+3)*2^k)) * √(2*(t-τ) + (1+α)/(2*γ)) * √(∫_τ^t ‖G‖²)`.
-/
theorem norm_pseudoParabolicDuhamel1DSmooth_le (k : ℕ) {τ t : ℝ} (ht : τ ≤ t)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ t)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ t) :
    ‖pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G‖ ≤
      (Real.sqrt 2 * (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k))) *
        Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) *
        Real.sqrt (∫ s in τ..t, ‖G s‖ ^ 2) := by
  set C_R : ℝ := max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)
  obtain ⟨hH_sq, hH_int_le⟩ := helmholtzResolvent1D_sq_bound hα k ht hG_meas hG_sq
  obtain ⟨u, hu_low, hu_sq⟩ := exists_duhamel_lift_of_memLp α hα β hβ γ hγ δ ht
    ((helmholtzResolvent1D α hα k).continuous.comp_aestronglyMeasurable hG_meas) hH_sq
  rw [pseudoParabolicDuhamel1DSmooth_eq_of_lowerOrder α hα β hβ γ hγ δ k τ t G u
    (by rw [pseudoParabolicDuhamel1D_def]; exact hu_low)]
  have hts_nn : 0 ≤ t - τ := sub_nonneg.mpr ht
  have hfac_nn : 0 ≤ 2 * (t - τ) + (1 + α) / (2 * γ) := by positivity
  have hG_nn : 0 ≤ ∫ s in τ..t, ‖G s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hsq : ‖u‖ ^ 2 ≤ ((Real.sqrt 2 * C_R) * Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) *
      Real.sqrt (∫ s in τ..t, ‖G s‖ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hfac_nn,
      Real.sq_sqrt hG_nn]
    exact (hu_sq.trans (mul_le_mul_of_nonneg_left hH_int_le (by positivity))).trans_eq (by ring)
  have hCR_nn : 0 ≤ C_R := by positivity
  nlinarith [norm_nonneg u, show 0 ≤ (Real.sqrt 2 * C_R) *
      Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) * Real.sqrt (∫ s in τ..t, ‖G s‖ ^ 2) by
    positivity]

/-! ### 3. Continuity in `t ∈ [τ, T]` in `W^{k+3,2}(ℝ)` -/

/-- For a continuous forcing `G : ℝ → W^{k+1,2}(ℝ)`, the smooth lift `W_smooth(t)` of
`Wkp.lowerOrder k ∘ G` equals `pseudoParabolicDuhamel1D (k + 1) τ t G` and is continuous on
`[τ, T]` in `W^{k+3,2}(ℝ)`. -/
private lemma continuousOn_pseudoParabolicDuhamel1DSmooth_of_succ {k : ℕ} {τ T : ℝ}
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)} (hG : ContinuousOn G (Set.Icc τ T)) :
    ContinuousOn (fun t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t
      (fun s ↦ Wkp.lowerOrder k (G s))) (Set.Icc τ T) := by
  refine (continuousOn_pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ (k + 1) hG).congr fun t ht ↦ ?_
  dsimp only; refine pseudoParabolicDuhamel1DSmooth_eq_of_lowerOrder α hα β hβ γ hγ δ k τ t _ _ ?_
  rw [pseudoParabolicDuhamel1D_def, pseudoParabolicDuhamel1D_def]
  have hint : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ (k + 3) (t - s)
        (helmholtzResolvent1D α hα (k + 1) (G s))) volume τ t :=
    ((continuousOn_pseudoParabolicDuhamel1D_integrand α hα β hβ γ hγ.le δ (k + 1) t hG).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [← Wkp.lowerOrderL_apply, ← (Wkp.lowerOrderL (k + 2)).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Wkp.lowerOrderL_apply, lowerOrder_pseudoParabolicSemigroup1D, lowerOrder_helmholtzResolvent1D]

/-- Frequency-truncation smoothing `P_R : W^{k,2}(ℝ) →L[ℝ] W^{k+1,2}(ℝ)` with `‖P_R u - u‖ → 0`
as `R → ∞`. -/
private def wkpFreqCutoffOne (k : ℕ) (R : ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (k + 1) :=
  wkpFourierMultiplier (k := k) (k' := k + 1) (d := -1) (by omega)
    (m := fun ξ : ℝ ↦ if |ξ| ≤ R then (1 : ℂ) else 0)
    ((measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).aestronglyMeasurable)
    (.of_forall fun ξ ↦ by dsimp only; rw [abs_neg]; split_ifs <;> simp)
    (Real.sqrt_nonneg (1 + (2 * Real.pi * max R 0) ^ 2))
    (.of_forall fun ξ ↦ by
      split_ifs with hξ
      · have hp : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
        have h1 : |ξ| ^ 2 ≤ (max R 0) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans (le_max_left R 0)) 2
        rw [norm_one, show ((-1 : ℤ) : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hp.le,
          ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hp)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_abs ξ, sq_nonneg (2 * Real.pi)])
      · rw [norm_zero]; positivity)

private lemma wkpFourier1D_wkpFreqCutoffOne_ae (k : ℕ) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D (k + 1) (wkpFreqCutoffOne k R u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae _ _ _ _ _ u

private lemma norm_lowerOrder_wkpFreqCutoffOne_sub_le (k : ℕ) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖Wkp.lowerOrder k (wkpFreqCutoffOne k R u) - u‖ ≤ ‖u‖ := by
  have hsq : ‖Wkp.lowerOrder k (wkpFreqCutoffOne k R u) - u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_wkp_eq_sum_integral_fourier k _, norm_sq_wkp_eq_sum_integral_fourier k u]
    refine Finset.sum_le_sum fun j _ ↦ integral_mono_ae
      (integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.2) _)
      (integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.2) u) ?_
    filter_upwards [Lp.coeFn_sub (wkpFourier1D k (Wkp.lowerOrder k (wkpFreqCutoffOne k R u)))
        (wkpFourier1D k u), wkpFourier1D_wkpFreqCutoffOne_ae k R u] with ξ hsub hmul
    rw [map_sub, hsub, Pi.sub_apply, wkpFourier1D_lowerOrder, hmul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_two_pi_nonneg ξ j.1); split_ifs <;> simp
  nlinarith [norm_nonneg (Wkp.lowerOrder k (wkpFreqCutoffOne k R u) - u), norm_nonneg u]

private lemma tendsto_lowerOrder_wkpFreqCutoffOne (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Tendsto (fun n : ℕ ↦ Wkp.lowerOrder k (wkpFreqCutoffOne k (n : ℝ) u)) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n : ℕ ↦ ‖Wkp.lowerOrder k (wkpFreqCutoffOne k (n : ℝ) u) - u‖ ^ 2)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ‖Wkp.lowerOrder k (wkpFreqCutoffOne k (n : ℝ) u) - u‖ ^ 2) =
        fun n : ℕ ↦ ∑ j : Fin (k + 1), ∫ ξ : ℝ,
          ({ξ : ℝ | (n : ℝ) < |ξ|}).indicator
            (fun ξ ↦ (2 * Real.pi * ξ) ^ (2 * j.1) * ‖wkpFourier1D k u ξ‖ ^ 2) ξ := by
      ext n; rw [norm_sq_wkp_eq_sum_integral_fourier k _]
      refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
      filter_upwards [
        Lp.coeFn_sub (wkpFourier1D k (Wkp.lowerOrder k (wkpFreqCutoffOne k (n : ℝ) u)))
          (wkpFourier1D k u), wkpFourier1D_wkpFreqCutoffOne_ae k (n : ℝ) u] with ξ hsub hmul
      rw [map_sub, hsub, Pi.sub_apply, wkpFourier1D_lowerOrder, hmul]
      by_cases h : |ξ| ≤ (n : ℝ)
      · have hnot : ξ ∉ {ξ : ℝ | (n : ℝ) < |ξ|} := not_lt.mpr h; simp [h, hnot]
      · have hmem : ξ ∈ {ξ : ℝ | (n : ℝ) < |ξ|} := lt_of_not_ge h; simp [h, hmem]
    rw [heq]; refine tendsto_sum_zero fun j _ ↦ ?_
    rw [show (0 : ℝ) = ∫ _ξ : ℝ, (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (2 * Real.pi * ξ) ^ (2 * j.1) * ‖wkpFourier1D k u ξ‖ ^ 2)
      (fun n ↦ (((continuous_const.mul continuous_id).pow _).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)).indicator
          (measurableSet_lt measurable_const continuous_abs.measurable))
      (integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.2) u)
      (fun n ↦ .of_forall fun ξ ↦ by
        have hp := pow_two_pi_nonneg ξ j.1
        by_cases h : (n : ℝ) < |ξ|
        · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact mul_nonneg hp (sq_nonneg _))
      (.of_forall fun ξ ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |ξ|) fun n hn ↦ by
        have hle : ¬ ((n : ℝ) < |ξ|) := not_lt.mpr ((Nat.le_ceil |ξ|).trans (Nat.cast_le.mpr hn))
        simp [hle])
  simpa [Function.comp_def] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Density of continuous `W^{k+1,2}(ℝ)`-valued curves inside `L²(τ, T; W^{k,2}(ℝ))`. -/
private lemma exists_continuous_succ_approx {k : ℕ} {τ T : ℝ} (hτT : τ ≤ T)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ Gn : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 1), Continuous Gn ∧
      ∫ s in τ..T, ‖G s - Wkp.lowerOrder k (Gn s)‖ ^ 2 ≤ ε ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hG_mem2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq_norm hG_meas).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hG_sq)
  have hG_mem2' : MemLp G (ENNReal.ofReal 2) μ := by simpa using hG_mem2
  obtain ⟨H, _, hH_dist, hH_cont, _⟩ := hG_mem2'.exists_hasCompactSupport_integral_rpow_sub_le
    two_pos (ε := (ε / 2) ^ 2) (by positivity)
  have hcont_PR (R : ℕ) :
      Continuous fun s ↦ Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s)) :=
    continuous_lowerOrder_comp ((wkpFreqCutoffOne k (R : ℝ)).continuous.comp hH_cont)
  have hPR_tendsto : Tendsto (fun R : ℕ ↦
      ∫ s in τ..T, ‖H s - Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s))‖ ^ 2)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _s in τ..T, (0 : ℝ) by simp]; simp_rw [intervalIntegral.integral_of_le hτT]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun s ↦ ‖H s‖ ^ 2)
      (fun R ↦ ((hH_cont.sub (hcont_PR R)).norm.pow 2).aestronglyMeasurable)
      (((by fun_prop : Continuous fun s ↦ ‖H s‖ ^ 2).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      (fun R ↦ .of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_lowerOrder_wkpFreqCutoffOne_sub_le k (R : ℝ) (H s)) 2)
      (.of_forall fun s ↦ by
        have hlim :=
          tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lowerOrder_wkpFreqCutoffOne k (H s))
        simpa only [norm_sub_rev, zero_pow two_ne_zero] using hlim.pow 2)
  obtain ⟨R, hR⟩ := (hPR_tendsto.eventually (gt_mem_nhds (by positivity : 0 < (ε / 2) ^ 2))).exists
  refine ⟨fun s ↦ wkpFreqCutoffOne k (R : ℝ) (H s),
    (wkpFreqCutoffOne k (R : ℝ)).continuous.comp hH_cont, ?_⟩
  have hH_dist' : ∫ s in τ..T, ‖G s - H s‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [intervalIntegral.integral_of_le hτT]; simpa [Real.rpow_two] using hH_dist
  have h_ii {f : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hf : Continuous f) :
      IntervalIntegrable (fun s ↦ ‖G s - f s‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      ((memLp_two_iff_integrable_sq_norm (hG_meas.sub hf.aestronglyMeasurable)).mp
        (hG_mem2.sub (memLp_two_Ioc_of_continuous hf)))
  have h2_int : IntervalIntegrable
      (fun s ↦ ‖H s - Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s))‖ ^ 2) volume τ T :=
    ((hH_cont.sub (hcont_PR R)).norm.pow 2).intervalIntegrable τ T
  have htri : ∫ s in τ..T, ‖G s - Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s))‖ ^ 2 ≤
      2 * (∫ s in τ..T, ‖G s - H s‖ ^ 2) +
      2 * (∫ s in τ..T, ‖H s - Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s))‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((h_ii hH_cont).const_mul 2) (h2_int.const_mul 2)]
    refine intervalIntegral.integral_mono_on hτT (h_ii (hcont_PR R))
      (((h_ii hH_cont).const_mul 2).add (h2_int.const_mul 2)) fun s _ ↦ ?_
    have hsq' := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (G s) (H s)
      (Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s)))) 2
    nlinarith [sq_nonneg
      (‖G s - H s‖ - ‖H s - Wkp.lowerOrder k (wkpFreqCutoffOne k (R : ℝ) (H s))‖)]
  linarith [hH_dist', hR.le]

/-- **Continuity of the parabolic `W^{k+3,2}(ℝ)` Duhamel integral**:
for `G ∈ L²(τ, T; W^{k,2}(ℝ))`, `t ↦ pseudoParabolicDuhamel1DSmooth ... τ t G` is continuous on
`[τ, T]` in `W^{k+3,2}(ℝ)`. -/
theorem continuousOn_pseudoParabolicDuhamel1DSmooth (k : ℕ) {τ T : ℝ}
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T) :
    ContinuousOn (fun t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G)
      (Set.Icc τ T) := by
  by_cases hτT : τ ≤ T
  · set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
    have hG_mem2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq_norm hG_meas).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hG_sq)
    set C₀ : ℝ := (Real.sqrt 2 * (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k))) *
        Real.sqrt (2 * (T - τ) + (1 + α) / (2 * γ))
    have hC₀_pos : 0 < C₀ := by
      have : 0 ≤ T - τ := sub_nonneg.mpr hτT
      have : 0 < max 1 α⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have : 0 < (k + 3 : ℝ) * 2 ^ k := by positivity
      have : 0 < 2 * (T - τ) + (1 + α) / (2 * γ) := by positivity
      positivity
    choose Gn hGn_cont hGn_dist using fun n : ℕ ↦ exists_continuous_succ_approx hτT hG_meas hG_sq
      (ε := (n + 1 : ℝ)⁻¹ / (C₀ + 1)) (by positivity)
    have hunif : TendstoUniformlyOn
        (fun n t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t
          (fun s ↦ Wkp.lowerOrder k (Gn n s)))
        (fun t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G)
        atTop (Set.Icc τ T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (N + 1 : ℝ)⁻¹ < ε :=
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds)).eventually (gt_mem_nhds hε)).exists
      refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
      rw [dist_eq_norm]
      have hGn_low := continuous_lowerOrder_comp (hGn_cont n)
      have hdiff_meas_T := hG_meas.sub hGn_low.aestronglyMeasurable
      have hdiff_sq_T : IntervalIntegrable
          (fun s ↦ ‖G s - Wkp.lowerOrder k (Gn n s)‖ ^ 2) volume τ T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
          ((memLp_two_iff_integrable_sq_norm hdiff_meas_T).mp
            (hG_mem2.sub (memLp_two_Ioc_of_continuous hGn_low)))
      rw [pseudoParabolicDuhamel1DSmooth_sub α hα β hβ γ hγ δ k ht.1
        (hG_meas.mono_measure (restrict_Ioc_le ht.2))
        (hG_sq.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2)))
        hGn_low.aestronglyMeasurable ((hGn_low.norm.pow 2).intervalIntegrable τ t)]
      have hbd := norm_pseudoParabolicDuhamel1DSmooth_le α hα β hβ γ hγ δ k ht.1
        (hdiff_meas_T.mono_measure (restrict_Ioc_le ht.2))
        (hdiff_sq_T.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2)))
      have hsqrt_int : Real.sqrt (∫ s in τ..t, ‖G s - Wkp.lowerOrder k (Gn n s)‖ ^ 2) ≤
          (n + 1 : ℝ)⁻¹ / (C₀ + 1) :=
        (Real.sqrt_le_sqrt ((integral_sq_mono_right ht hdiff_sq_T).trans (hGn_dist n))).trans_eq
          (Real.sqrt_sq (by positivity))
      have hC_le : (Real.sqrt 2 * (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k))) *
            Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) ≤ C₀ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.2])) (by positivity)
      have hn_le : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hfinal : C₀ * ((n + 1 : ℝ)⁻¹ / (C₀ + 1)) < (n + 1 : ℝ)⁻¹ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C₀ + 1)]
        nlinarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
      exact (hbd.trans (mul_le_mul hC_le hsqrt_int (Real.sqrt_nonneg _) hC₀_pos.le)).trans_lt
        (lt_trans (lt_of_lt_of_le hfinal hn_le) hN)
    exact hunif.continuousOn (.of_forall fun n ↦
      continuousOn_pseudoParabolicDuhamel1DSmooth_of_succ α hα β hβ γ hγ δ
        (hGn_cont n).continuousOn)
  · rw [Set.Icc_eq_empty hτT]; exact continuousOn_empty _

/-! ### 4. Maximal `L²(τ, T; W^{k+4,2}(ℝ))` Regularity via Schur / Young Convolution -/

/-- Schur's test / Young's `L¹ * L² → L²` convolution inequality on `[τ, T]` for `r ↦ exp(-c r)`. -/
private lemma integral_sq_causal_exp_conv_le {c : ℝ} (hc : 0 < c) {τ T : ℝ} (hτT : τ ≤ T)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc τ T)))
    (hf_sq : Integrable (fun s ↦ f s ^ 2) (volume.restrict (Set.Ioc τ T))) :
    Integrable (fun t : ℝ ↦ (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) ^ 2)
        (volume.restrict (Set.Ioc τ T)) ∧
      ∫ t in τ..T, (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) ^ 2 ≤
        c⁻¹ ^ 2 * ∫ s in τ..T, f s ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  let K : ℝ × ℝ → ℝ :=
    ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator fun p ↦ Real.exp (-c * (p.1 - p.2)) * f p.2 ^ 2
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_fst.sub continuous_snd))).aestronglyMeasurable).mul
      (hf_sq.aestronglyMeasurable.comp_snd)).indicator
        (measurableSet_le continuous_snd.measurable continuous_fst.measurable)
  have hK_nn (p : ℝ × ℝ) : 0 ≤ K p := by
    dsimp only [K]; by_cases h : p.2 ≤ p.1
    · rw [Set.indicator_of_mem h]; positivity
    · rw [Set.indicator_of_notMem h]
  have hslice_s (s : ℝ) (hs : s ∈ Set.Ioc τ T) :
      ∫ t : ℝ, K (t, s) ∂μ = (∫ t in s..T, Real.exp (-c * (t - s))) * f s ^ 2 := by
    rw [intervalIntegral.integral_of_le hs.2, ← integral_mul_const,
      show ∫ t : ℝ, K (t, s) ∂μ = ∫ t in Set.Ioc τ T, (Set.Ici s).indicator
        (fun t ↦ Real.exp (-c * (t - s)) * f s ^ 2) t from
        integral_congr_ae (.of_forall fun t ↦ by simp [K, Set.indicator, Set.mem_Ici]),
      setIntegral_indicator (measurableSet_Ici (a := s)),
      show Set.Ioc τ T ∩ Set.Ici s = Set.Icc s T by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩⟩,
      integral_Icc_eq_integral_Ioc]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]; refine ⟨.of_forall fun s ↦ ?_, ?_⟩
    · have hcont : Continuous fun t : ℝ ↦ Real.exp (-c * (t - s)) * f s ^ 2 := by fun_prop
      exact ((hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        (measurableSet_Ici (a := s))).congr
          (.of_forall fun t ↦ by simp [K, Set.indicator, Set.mem_Ici])
    · refine (hf_sq.const_mul c⁻¹).mono' (hK_meas.norm.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_congr_ae (.of_forall fun t ↦ Real.norm_of_nonneg (hK_nn (t, s))), hslice_s s hs]
      exact (mul_le_mul_of_nonneg_right (integral_exp_neg_sub_left_le_inv hc s T)
        (sq_nonneg (f s))).trans_eq (by ring)
  have hpt : ∀ t ∈ Set.Ioc τ T,
      (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) ^ 2 ≤ c⁻¹ * ∫ s : ℝ, K (t, s) ∂μ := by
    intro t ht
    set μt : Measure ℝ := volume.restrict (Set.Ioc τ t)
    let a : ℝ → ℝ := fun s ↦ Real.exp (-(c / 2) * (t - s))
    let b : ℝ → ℝ := fun s ↦ Real.exp (-(c / 2) * (t - s)) * |f s|
    have ha_cont : Continuous a := by dsimp only [a]; fun_prop
    have hb_meas : AEStronglyMeasurable b μt := ha_cont.aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable (hf_meas.mono_measure (restrict_Ioc_le ht.2)))
    have hb_mem2 : MemLp b 2 μt := by
      rw [memLp_two_iff_integrable_sq hb_meas]
      refine (hf_sq.mono_measure (restrict_Ioc_le ht.2)).mono' (hb_meas.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [b]; rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq_abs, ← Real.exp_nat_mul]
      have hexp1 : Real.exp ((2 : ℕ) * (-(c / 2) * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by push_cast; nlinarith [sub_nonneg.mpr hs.2])
      nlinarith [sq_nonneg (f s)]
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_two_Ioc_of_continuous ha_cont)
      hb_mem2
    have hprod_eq : (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) = ∫ s, a s * b s ∂μt := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      exact integral_congr_ae (.of_forall fun s ↦ by
        dsimp only [a, b]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
    have ha_sq : ∫ s, a s ^ 2 ∂μt ≤ c⁻¹ := by
      rw [show ∫ s, a s ^ 2 ∂μt = ∫ s in τ..t, Real.exp (-c * (t - s)) by
        rw [intervalIntegral.integral_of_le ht.1.le]
        exact integral_congr_ae (.of_forall fun s ↦ by
          dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)]
      exact integral_exp_neg_sub_le_inv hc τ t
    have hb_sq : ∫ s, b s ^ 2 ∂μt = ∫ s : ℝ, K (t, s) ∂μ := by
      rw [show ∫ s : ℝ, K (t, s) ∂μ = ∫ s in Set.Ioc τ T, (Set.Iic t).indicator
          (fun s ↦ Real.exp (-c * (t - s)) * f s ^ 2) s from
          integral_congr_ae (.of_forall fun s ↦ by simp [K, Set.indicator, Set.mem_Iic]),
        setIntegral_indicator measurableSet_Iic, set_Ioc_inter_Iic ht]
      exact integral_congr_ae (.of_forall fun s ↦ by
        dsimp only [b]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
    rw [← hprod_eq, hb_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right ha_sq (integral_nonneg fun s ↦ hK_nn (t, s)))
  have hconv_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) ^ 2) μ :=
    (aestronglyMeasurable_causal_integral (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_fst.sub continuous_snd))).aestronglyMeasurable).mul
      ((continuous_abs.comp_aestronglyMeasurable hf_meas).comp_snd))).pow 2
  have hK_lhs_int := hK_int.integral_prod_left.const_mul c⁻¹
  have hint_lhs : Integrable (fun t : ℝ ↦ (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) ^ 2) μ :=
    hK_lhs_int.mono' hconv_meas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t ht)
  refine ⟨hint_lhs, ?_⟩
  rw [intervalIntegral.integral_of_le hτT, intervalIntegral.integral_of_le hτT]
  calc ∫ t, (∫ s in τ..t, Real.exp (-c * (t - s)) * |f s|) ^ 2 ∂μ
      ≤ ∫ t, c⁻¹ * (∫ s, K (t, s) ∂μ) ∂μ := integral_mono_ae hint_lhs hK_lhs_int
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hpt))
    _ = c⁻¹ * ∫ s, (∫ t, K (t, s) ∂μ) ∂μ := by
        rw [integral_const_mul, integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int]
    _ ≤ c⁻¹ * ∫ s, c⁻¹ * f s ^ 2 ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae hK_int.integral_prod_right
          (hf_sq.const_mul c⁻¹) ?_) (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [hslice_s s hs]
        exact mul_le_mul_of_nonneg_right (integral_exp_neg_sub_left_le_inv hc s T) (sq_nonneg _)
    _ = c⁻¹ ^ 2 * ∫ s, f s ^ 2 ∂μ := by rw [integral_const_mul]; ring

/-- Frequency-wise maximal `L²_t` bound for the causal Duhamel multiplier when `γ > 0`:
`∫_τ^T (2πξ)⁴ ‖∫_τ^t exp(-(t - s) μ(ξ)) f(s) ds‖² dt` is bounded by
`((T - τ)² + ((1 + α) / γ)²) ∫_τ^T ‖f(s)‖² ds`. -/
private lemma integral_sq_duhamel_freq_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (δ : ℝ) {τ T : ℝ} (hτT : τ ≤ T) (ξ : ℝ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc τ T)))
    (hf_sq : Integrable (fun s ↦ ‖f s‖ ^ 2) (volume.restrict (Set.Ioc τ T))) :
    ∫ t in τ..T, (2 * Real.pi * ξ) ^ 4 *
        ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2 ≤
      ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2) * ∫ s in τ..T, ‖f s‖ ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hmeas_int : AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s) μ :=
    aestronglyMeasurable_causal_integral
      (((continuous_pseudoParabolicSemigroupSymbol hα β γ δ).comp
        ((continuous_fst.sub continuous_snd).prodMk continuous_const)).aestronglyMeasurable.mul
        hf_meas.comp_snd)
  have hf_int_t : ∀ t ∈ Set.Ioc τ T,
      Integrable (fun s ↦ ‖f s‖) (volume.restrict (Set.Ioc τ t)) := fun t ht ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
      (intervalIntegrable_of_sq_intervalIntegrable ht.1.le (hf_meas.mono_measure
        (restrict_Ioc_le ht.2)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
          (hf_sq.mono_measure (restrict_Ioc_le ht.2)))).norm
  have hint_nn : 0 ≤ ∫ s in τ..T, ‖f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hτT fun _ _ ↦ sq_nonneg _
  have h4_nn : 0 ≤ (2 * Real.pi * ξ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
  rcases le_or_gt ((2 * Real.pi * ξ) ^ 2) 1 with hle | hgt
  · have hω4 : (2 * Real.pi * ξ) ^ 4 ≤ 1 := by
      simpa only [← pow_mul, one_pow] using pow_le_pow_left₀ (sq_nonneg (2 * Real.pi * ξ)) hle 2
    have hpt : ∀ t ∈ Set.Ioc τ T, (2 * Real.pi * ξ) ^ 4 *
          ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2 ≤
        (T - τ) * ∫ s in τ..T, ‖f s‖ ^ 2 := fun t ht ↦ by
      have hm_t := hf_meas.mono_measure (restrict_Ioc_le ht.2)
      have hnorm : ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ≤
          ∫ s in τ..t, ‖f s‖ := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
          (integrable_semigroup_mul_norm hα hβ hγ.le δ ξ hm_t (hf_int_t t ht))
          (hf_int_t t ht) (.of_forall fun s ↦ ?_))
        dsimp only; rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ.le δ (t - s) ξ)
      exact (mul_le_of_le_one_left (sq_nonneg _) hω4).trans
        (((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
          (sq_integral_norm_le_len_mul_sq ht.1.le hm_t
            (hf_sq.mono_measure (restrict_Ioc_le ht.2)))).trans
          (mul_le_mul (by linarith [ht.2]) (integral_sq_mono_right ⟨ht.1.le, ht.2⟩
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr hf_sq))
            (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _)
            (sub_nonneg.mpr hτT)))
    have hint_lhs : Integrable (fun t : ℝ ↦ (2 * Real.pi * ξ) ^ 4 *
        ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2) μ :=
      (integrable_const ((T - τ) * ∫ s in τ..T, ‖f s‖ ^ 2)).mono'
        ((hmeas_int.norm.pow 2).const_mul _) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg h4_nn (sq_nonneg _))]; exact hpt t ht)
    rw [intervalIntegral.integral_of_le hτT]
    have hle_i := integral_mono_ae hint_lhs (integrable_const ((T - τ) * ∫ s in τ..T, ‖f s‖ ^ 2))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hpt))
    rw [show ∫ _ : ℝ, (T - τ) * (∫ s in τ..T, ‖f s‖ ^ 2) ∂μ =
      (T - τ) ^ 2 * ∫ s in τ..T, ‖f s‖ ^ 2 by simp [μ, Measure.real, Real.volume_Ioc, hτT]; ring]
      at hle_i
    nlinarith [show 0 ≤ ((1 + α) / γ) ^ 2 * ∫ s in τ..T, ‖f s‖ ^ 2 by positivity]
  · set c : ℝ := (γ / (1 + α)) * (2 * Real.pi * ξ) ^ 2
    have hre := re_pseudoParabolicSymbol_ge_of_one_le_local hα hβ hγ δ ξ hgt.le
    have hconv := integral_sq_causal_exp_conv_le (by positivity : 0 < c) hτT hf_meas.norm hf_sq
    have hpt : ∀ t ∈ Set.Ioc τ T,
        ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2 ≤
          (∫ s in τ..t, Real.exp (-c * (t - s)) * |‖f s‖|) ^ 2 := fun t ht ↦ by
      have hm_t := hf_meas.mono_measure (restrict_Ioc_le ht.2)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      have hrhs_int : Integrable (fun s ↦ Real.exp (-c * (t - s)) * |‖f s‖|)
          (volume.restrict (Set.Ioc τ t)) := by
        refine (hf_int_t t ht).mono' (((by fun_prop : Continuous fun s ↦ Real.exp (-c * (t - s))
            ).aestronglyMeasurable).mul (continuous_abs.comp_aestronglyMeasurable hm_t.norm)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (by positivity), abs_norm]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hs.2, show 0 < c by positivity]))
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (integrable_semigroup_mul_norm hα hβ hγ.le δ ξ hm_t (hf_int_t t ht))
          hrhs_int ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, norm_pseudoParabolicSemigroupSymbol, max_eq_left (sub_nonneg.mpr hs.2),
        abs_norm]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith [sub_nonneg.mpr hs.2])) (norm_nonneg _)
    have hint_lhs : Integrable (fun t : ℝ ↦
        ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2) μ :=
      hconv.1.mono' (hmeas_int.norm.pow 2) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t ht)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτT]
    have hle1 : ∫ t, ‖∫ s in τ..t, pseudoParabolicSemigroupSymbol α β γ δ (t - s) ξ * f s‖ ^ 2 ∂μ ≤
        c⁻¹ ^ 2 * ∫ s in τ..T, ‖f s‖ ^ 2 :=
      (integral_mono_ae hint_lhs hconv.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall hpt))).trans (by simpa only [intervalIntegral.integral_of_le hτT] using hconv.2)
    have hξ0 : ξ ≠ 0 := by intro h0; subst h0; norm_num at hgt
    have heq_c : (2 * Real.pi * ξ) ^ 4 * c⁻¹ ^ 2 = ((1 + α) / γ) ^ 2 := by
      dsimp only [c]; field_simp [hγ.ne', (by positivity : (1 + α) ≠ 0), Real.pi_ne_zero, hξ0]
    nlinarith [mul_le_mul_of_nonneg_left hle1 h4_nn, heq_c,
      show 0 ≤ (T - τ) ^ 2 * ∫ s in τ..T, ‖f s‖ ^ 2 by positivity]

/-- Product-space integrability and global `L²_t H^{m+2}_x` energy bound for the causal Duhamel
symbol integral `Ψ(t, ξ) = ∫_τ^t exp(-(t - s) μ(ξ)) F(s, ξ) ds`. -/
private lemma integrable_duhamel_top_freq_prod {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (δ : ℝ) (m : ℕ) {τ T : ℝ} (hτT : τ ≤ T) {F : ℝ × ℝ → ℂ} (hF_sm : StronglyMeasurable F)
    (hF_sq : Integrable (fun p : ℝ × ℝ ↦ ‖F p‖ ^ 2)
      ((volume.restrict (Set.Ioc τ T)).prod volume))
    (hF_top : Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2) ^ (2 * m) * ‖F p‖ ^ 2)
      ((volume.restrict (Set.Ioc τ T)).prod volume)) :
    let Ψ : ℝ × ℝ → ℂ := fun p ↦
      ∫ s in τ..p.1, pseudoParabolicSemigroupSymbol α β γ δ (p.1 - s) p.2 * F (s, p.2)
    let Φ : ℝ × ℝ → ℝ := fun p ↦ (2 * Real.pi * p.2) ^ (2 * (m + 2)) * ‖Ψ p‖ ^ 2
    Integrable Φ ((volume.restrict (Set.Ioc τ T)).prod volume) ∧
      ∫ p : ℝ × ℝ, Φ p ∂((volume.restrict (Set.Ioc τ T)).prod volume) ≤
        ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2) *
          ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * m) * ‖F p‖ ^ 2
            ∂((volume.restrict (Set.Ioc τ T)).prod volume) := by
  intro Ψ Φ
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hF_meas : AEStronglyMeasurable F (μ.prod volume) := hF_sm.aestronglyMeasurable
  have hΨ_meas : AEStronglyMeasurable Ψ (μ.prod volume) := by
    let M : (ℝ × ℝ) × ℝ → ℂ := ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}).indicator fun q ↦
      pseudoParabolicSemigroupSymbol α β γ δ (q.1.1 - q.2) q.1.2 * F (q.2, q.1.2)
    have hM_meas : AEStronglyMeasurable M ((μ.prod volume).prod μ) :=
      ((((continuous_pseudoParabolicSemigroupSymbol hα β γ δ).comp
        (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))).aestronglyMeasurable).mul
        (hF_sm.comp_measurable (continuous_snd.measurable.prodMk
          (continuous_snd.comp continuous_fst).measurable)).aestronglyMeasurable).indicator
            (measurableSet_le continuous_snd.measurable
              (continuous_fst.comp continuous_fst).measurable)
    refine hM_meas.integral_prod_right'.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume)).ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    dsimp only [Ψ]
    rw [show ∫ s : ℝ, M (p, s) ∂μ = ∫ s in Set.Ioc τ T, (Set.Iic p.1).indicator
          (fun s ↦ pseudoParabolicSemigroupSymbol α β γ δ (p.1 - s) p.2 * F (s, p.2)) s from
          integral_congr_ae (.of_forall fun s ↦ by simp [M, Set.indicator, Set.mem_Iic]),
      setIntegral_indicator measurableSet_Iic, set_Ioc_inter_Iic hp,
      intervalIntegral.integral_of_le hp.1.le]
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod volume) :=
    ((continuous_const.mul continuous_snd).pow _).aestronglyMeasurable.mul (hΨ_meas.norm.pow 2)
  have hslice_int : ∀ᵐ ξ ∂volume, Integrable (fun t ↦ Φ (t, ξ)) μ ∧
      ∫ t, Φ (t, ξ) ∂μ ≤ ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2) *
        ∫ s, (2 * Real.pi * ξ) ^ (2 * m) * ‖F (s, ξ)‖ ^ 2 ∂μ := by
    filter_upwards [hF_meas.prodMk_right, (integrable_prod_iff' (hF_meas.norm.pow 2)).mp hF_sq |>.1,
      hΦ_meas.prodMk_right] with ξ hmξ hsqξ hΦmξ
    have h2m4 : (2 * Real.pi * ξ) ^ (2 * (m + 2)) =
        (2 * Real.pi * ξ) ^ (2 * m) * (2 * Real.pi * ξ) ^ 4 := by
      rw [← pow_add, show 2 * m + 4 = 2 * (m + 2) by omega]
    have hfreq := integral_sq_duhamel_freq_le hα hβ hγ δ hτT ξ hmξ hsqξ
    have hΦ_slice_int : Integrable (fun t ↦ Φ (t, ξ)) μ := by
      have hint1 : Integrable (fun s ↦ ‖F (s, ξ)‖) μ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp
          (intervalIntegrable_of_sq_intervalIntegrable hτT hmξ
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr hsqξ)).norm
      refine (integrable_const ((2 * Real.pi * ξ) ^ (2 * (m + 2)) *
          (∫ s, ‖F (s, ξ)‖ ∂μ) ^ 2)).mono' hΦmξ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hp := pow_two_pi_nonneg ξ (m + 2)
      dsimp only [Φ, Ψ]; rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hp
      rw [intervalIntegral.integral_of_le ht.1.le]
      have hsub := hint1.mono_measure (restrict_Ioc_le ht.2)
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae
        (integrable_semigroup_mul_norm hα hβ hγ.le δ ξ (hmξ.mono_measure (restrict_Ioc_le ht.2))
          hsub) hsub (.of_forall fun s ↦ by
            dsimp only; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
              (norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ.le δ (t - s) ξ))).trans
        (setIntegral_mono_set hint1 (.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))))
    refine ⟨hΦ_slice_int, ?_⟩
    rw [show ∫ t, Φ (t, ξ) ∂μ = (2 * Real.pi * ξ) ^ (2 * m) *
          ∫ t in τ..T, (2 * Real.pi * ξ) ^ 4 * ‖Ψ (t, ξ)‖ ^ 2 by
        rw [intervalIntegral.integral_of_le hτT, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only [Φ]; rw [h2m4]; ring),
      integral_const_mul, ← intervalIntegral.integral_of_le hτT]
    linarith [mul_le_mul_of_nonneg_left hfreq (pow_two_pi_nonneg ξ m)]
  have hint_prod : Integrable Φ (μ.prod volume) := by
    rw [integrable_prod_iff' hΦ_meas]; refine ⟨hslice_int.mono fun _ h ↦ h.1, ?_⟩
    refine (hF_top.integral_prod_right.const_mul ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2)).mono'
      (hΦ_meas.norm.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right' ?_
    filter_upwards [hslice_int] with ξ ⟨_, hbdξ⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (.of_forall fun t ↦ Real.norm_of_nonneg
        (mul_nonneg (pow_two_pi_nonneg ξ (m + 2)) (sq_nonneg _)))]
    exact hbdξ
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod_symm _ hint_prod, integral_prod_symm _ hF_top, ← integral_const_mul]
  exact integral_mono_ae hint_prod.integral_prod_right (hF_top.integral_prod_right.const_mul _)
    (hslice_int.mono fun _ h ↦ h.2)

/-- Measurability of a pointwise `W^{m+1,2}(ℝ)` lift built from an a.e. strongly measurable
`W^{m,2}(ℝ)` curve via the frequency-truncation approximations `wkpFreqCutoffOne m n`. -/
private lemma aestronglyMeasurable_of_fourier_lift {m : ℕ} {τ T : ℝ}
    {W4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (m + 1)}
    (hlow_meas : AEStronglyMeasurable (fun t ↦ Wkp.lowerOrder m (W4 t))
      (volume.restrict (Set.Ioc τ T))) :
    AEStronglyMeasurable W4 (volume.restrict (Set.Ioc τ T)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ ↦ (wkpFreqCutoffOne m (n : ℝ)).continuous.comp_aestronglyMeasurable hlow_meas)
    (.of_forall fun t ↦ ?_)
  have heq : ∀ n : ℕ, wkpFreqCutoffOne m (n : ℝ) (Wkp.lowerOrder m (W4 t)) =
      Wkp.lowerOrder (m + 1) (wkpFreqCutoffOne (m + 1) (n : ℝ) (W4 t)) := fun n ↦ by
    apply wkp_eq_of_wkpFourier1D_ae_eq; rw [wkpFourier1D_lowerOrder]
    filter_upwards [wkpFourier1D_wkpFreqCutoffOne_ae m (n : ℝ) (Wkp.lowerOrder m (W4 t)),
      wkpFourier1D_wkpFreqCutoffOne_ae (m + 1) (n : ℝ) (W4 t)] with ξ h1 h2
    rw [h1, h2, wkpFourier1D_lowerOrder]
  simpa only [heq] using tendsto_lowerOrder_wkpFreqCutoffOne (m + 1) (W4 t)

/-- `L²_t` energy bound on `[τ, T]` for `pseudoParabolicDuhamel1DSmooth`, obtained by integrating
the uniform pointwise estimate `norm_pseudoParabolicDuhamel1DSmooth_le`. -/
private lemma integral_sq_pseudoParabolicDuhamel1DSmooth_le (k : ℕ) {τ T : ℝ} (hτT : τ ≤ T)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T) :
    let W3 := fun t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G
    Integrable (fun t ↦ ‖W3 t‖ ^ 2) (volume.restrict (Set.Ioc τ T)) ∧
      ∫ t, ‖W3 t‖ ^ 2 ∂(volume.restrict (Set.Ioc τ T)) ≤
        (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) ^ 2 *
          (2 * (T - τ) * (2 * (T - τ) + (1 + α) / (2 * γ))) * ∫ s in τ..T, ‖G s‖ ^ 2 := by
  intro W3; set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  set C_R : ℝ := max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)
  have hW3_sq_int : Integrable (fun t ↦ ‖W3 t‖ ^ 2) μ :=
    (((continuousOn_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k hG_meas hG_sq).norm.pow
      2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨hW3_sq_int, ?_⟩
  have hpt3 : ∀ t ∈ Set.Ioc τ T, ‖W3 t‖ ^ 2 ≤
      C_R ^ 2 * (2 * (2 * (T - τ) + (1 + α) / (2 * γ))) * ∫ s in τ..T, ‖G s‖ ^ 2 := fun t ht ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_pseudoParabolicDuhamel1DSmooth_le α hα β hβ γ hγ δ k ht.1.le
        (hG_meas.mono_measure (restrict_Ioc_le ht.2))
        (hG_sq.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2)))) 2
    have hts_nn : 0 ≤ t - τ := sub_nonneg.mpr ht.1.le
    have hfac_nn : 0 ≤ 2 * (t - τ) + (1 + α) / (2 * γ) := by positivity
    have hG_nn : 0 ≤ ∫ s in τ..t, ‖G s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hfac_nn,
      Real.sq_sqrt hG_nn] at hsq
    calc ‖W3 t‖ ^ 2
        ≤ 2 * C_R ^ 2 * (2 * (t - τ) + (1 + α) / (2 * γ)) * ∫ s in τ..t, ‖G s‖ ^ 2 := hsq
      _ ≤ 2 * C_R ^ 2 * (2 * (T - τ) + (1 + α) / (2 * γ)) * ∫ s in τ..T, ‖G s‖ ^ 2 := by
          have hmono := integral_sq_mono_right ⟨ht.1.le, ht.2⟩ hG_sq
          have hle : 2 * (t - τ) + (1 + α) / (2 * γ) ≤ 2 * (T - τ) + (1 + α) / (2 * γ) := by
            linarith [ht.2]
          gcongr
      _ = C_R ^ 2 * (2 * (2 * (T - τ) + (1 + α) / (2 * γ))) * ∫ s in τ..T, ‖G s‖ ^ 2 := by ring
  have hle := integral_mono_ae hW3_sq_int
    (integrable_const (C_R ^ 2 * (2 * (2 * (T - τ) + (1 + α) / (2 * γ))) *
      ∫ s in τ..T, ‖G s‖ ^ 2)) ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hpt3))
  simpa [μ, Measure.real, Real.volume_Ioc, hτT] using hle.trans_eq (by
    simp [μ, Measure.real, Real.volume_Ioc, hτT]; ring)

/-- **Maximal `L²(τ, T; W^{k+4,2}(ℝ))` regularity for the parabolic Duhamel operator (`γ > 0`)**:
given `α > 0`, `β ≥ 0`, `γ > 0`, `δ : ℝ`, `k : ℕ`, `τ ≤ T`, and `G ∈ L²(τ, T; W^{k,2}(ℝ))`,
there exists an a.e. strongly measurable curve `W4 : ℝ → W^{k+4,2}(ℝ)` whose order-`k+3`
projection equals `pseudoParabolicDuhamel1DSmooth ... τ t G` a.e. on `(τ, T]`, such that
`t ↦ ‖wkpDeriv1D (k + 3) (W4 t)‖²` is interval integrable on `[τ, T]` with
`∫_τ^T ‖∂_x W4(t)‖_{W^{k+3,2}}² dt ≤ C_max * ∫_τ^T ‖G(s)‖_{W^{k,2}}² ds`. -/
theorem exists_pseudoParabolicDuhamel1D_lift4_and_L2_bound (k : ℕ) {τ T : ℝ} (hτT : τ ≤ T)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T) :
    ∃ W4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 4),
      AEStronglyMeasurable W4 (volume.restrict (Set.Ioc τ T)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc τ T)),
        Wkp.lowerOrder (k + 3) (W4 t) =
          pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G) ∧
      IntervalIntegrable (fun t ↦ ‖wkpDeriv1D (k + 3) (W4 t)‖ ^ 2) volume τ T ∧
      ∫ t in τ..T, ‖wkpDeriv1D (k + 3) (W4 t)‖ ^ 2 ≤
        (max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)) ^ 2 *
          (2 * (T - τ) * (2 * (T - τ) + (1 + α) / (2 * γ)) +
            ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2)) *
          ∫ s in τ..T, ‖G s‖ ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  set C_R : ℝ := max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k)
  let H : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) := fun s ↦ helmholtzResolvent1D α hα k (G s)
  have hH_meas := (helmholtzResolvent1D α hα k).continuous.comp_aestronglyMeasurable hG_meas
  obtain ⟨hH_sq, hH_int_le⟩ := helmholtzResolvent1D_sq_bound hα k hτT hG_meas hG_sq
  obtain ⟨F, hF_sm, hF_sec, hF_int, hF_sum⟩ := exists_joint_fourier_rep hτT hH_meas hH_sq
  have hF_sq : Integrable (fun p : ℝ × ℝ ↦ ‖F p‖ ^ 2) (μ.prod volume) := by
    simpa using hF_int ⟨0, Nat.zero_lt_succ (k + 2)⟩
  let Ψ : ℝ × ℝ → ℂ := fun p ↦
    ∫ s in τ..p.1, pseudoParabolicSemigroupSymbol α β γ δ (p.1 - s) p.2 * F (s, p.2)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (2 * Real.pi * p.2) ^ (2 * (k + 4)) * ‖Ψ p‖ ^ 2
  have hΦ_int := integrable_duhamel_top_freq_prod hα hβ hγ δ (k + 2) hτT hF_sm hF_sq
    (hF_int ⟨k + 2, Nat.lt_succ_self (k + 2)⟩)
  have hΦ_ae_t : ∀ᵐ t ∂μ, Integrable (fun ξ : ℝ ↦ Φ (t, ξ)) volume :=
    (integrable_prod_iff hΦ_int.1.aestronglyMeasurable).mp hΦ_int.1 |>.1
  let W3 := fun t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k τ t G
  have hW3_fourier : ∀ t ∈ Set.Ioc τ T,
      (wkpFourier1D (k + 3) (W3 t) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ Ψ (t, ξ) := fun t ht ↦ by
    rw [← wkpFourier1D_lowerOrder (k + 2) (W3 t),
      lowerOrder_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k ht.1.le
        (hG_meas.mono_measure (restrict_Ioc_le ht.2))
        (hG_sq.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2))),
      pseudoParabolicDuhamel1D_def]
    exact wkpFourier1D_integral_semigroup_ae hα hβ hγ.le δ ht.1.le
      (hH_meas.mono_measure (restrict_Ioc_le ht.2))
      (hH_sq.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2)))
      (hF_sm.aestronglyMeasurable.mono_measure (Measure.prod_mono (restrict_Ioc_le ht.2) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hF_sec)
      (hF_sq.mono_measure (Measure.prod_mono (restrict_Ioc_le ht.2) le_rfl))
  have hex4 : ∀ᵐ t ∂μ, ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 4),
      Wkp.lowerOrder (k + 3) u = W3 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hΦ_ae_t] with t ht hΦt
    have hall : ∀ j ≤ k + 4, Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpValue1D (k + 3) (W3 t))) ξ‖ ^ 2)
        volume := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · have h := integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp hlt) (W3 t)
        rwa [wkpFourier1D_def] at h
      · exact hΦt.congr ((hW3_fourier t ht).mono fun _ hξ ↦ by
          dsimp only [Φ]; rw [← wkpFourier1D_def, hξ])
    obtain ⟨u, hu_val, _⟩ :=
      existsUnique_wkp_of_forall_integrable_fourier (k + 4) (wkpValue1D (k + 3) (W3 t)) hall
    exact ⟨u, wkpValue1D_injective (k + 3) (by rw [wkpValue1D_lowerOrder, hu_val])⟩
  classical
  let W4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 4) := fun t ↦
    if h : ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 4), Wkp.lowerOrder (k + 3) u = W3 t then
      h.choose else 0
  have hW4_low : ∀ᵐ t ∂μ, Wkp.lowerOrder (k + 3) (W4 t) = W3 t :=
    hex4.mono fun t ht ↦ by simp only [W4, ht, ↓reduceDIte]; exact ht.choose_spec
  have hW4_meas : AEStronglyMeasurable W4 μ := aestronglyMeasurable_of_fourier_lift
    ((((continuousOn_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ k hG_meas
      hG_sq).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).congr
          (hW4_low.mono fun _ h ↦ h.symm))
  have hderiv_sq_ae : ∀ᵐ t ∂μ,
      ‖wkpDeriv1D (k + 3) (W4 t)‖ ^ 2 ≤ ‖W3 t‖ ^ 2 + ∫ ξ : ℝ, Φ (t, ξ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hW4_low, hΦ_ae_t] with t ht hlow _
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 2)
      (wkpDeriv1D (k + 3) (W4 t)), lowerOrder_wkpDeriv1D, hlow,
      ← norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_wkpDeriv1D_le (k + 2) (W3 t)) 2
    have h2 : ‖wkpIterDeriv1D (k + 3) (k + 3) le_rfl (wkpDeriv1D (k + 3) (W4 t))‖ ^ 2 =
        ∫ ξ : ℝ, Φ (t, ξ) := by
      rw [← wkpIterDeriv1D_succ_apply (k + 3) (k + 3) le_rfl (W4 t),
        norm_sq_wkpIterDeriv1D_eq_integral (k + 4) (k + 4) le_rfl (W4 t)]
      exact integral_congr_ae ((hW3_fourier t ht).mono fun _ hξ ↦ by
        dsimp only [Φ]; rw [← wkpFourier1D_lowerOrder (k + 3) (W4 t), hlow, hξ])
    linarith
  obtain ⟨hW3_sq_int, hW3_sq_bd⟩ :=
    integral_sq_pseudoParabolicDuhamel1DSmooth_le α hα β hβ γ hγ δ k hτT hG_meas hG_sq
  have hdom_int := hW3_sq_int.add hΦ_int.1.integral_prod_left
  have hderiv_int : Integrable (fun t ↦ ‖wkpDeriv1D (k + 3) (W4 t)‖ ^ 2) μ :=
    hdom_int.mono' (((wkpDeriv1D (k + 3)).continuous.comp_aestronglyMeasurable hW4_meas).norm.pow 2)
      (hderiv_sq_ae.mono fun _ ht ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht)
  have hFk2_le : ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * (k + 2)) * ‖F p‖ ^ 2 ∂(μ.prod volume) ≤
      ∫ s in τ..T, ‖H s‖ ^ 2 := by
    rw [← hF_sum]
    exact Finset.single_le_sum
      (f := fun j : Fin (k + 3) ↦
        ∫ p : ℝ × ℝ, (2 * Real.pi * p.2) ^ (2 * j.1) * ‖F p‖ ^ 2 ∂(μ.prod volume))
      (fun j _ ↦ integral_nonneg fun p : ℝ × ℝ ↦
        mul_nonneg (pow_two_pi_nonneg p.2 j.1) (sq_nonneg _))
      (Finset.mem_univ ⟨k + 2, Nat.lt_succ_self (k + 2)⟩)
  have hΦ_total : ∫ t, (∫ ξ : ℝ, Φ (t, ξ)) ∂μ ≤
      C_R ^ 2 * ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2) * ∫ s in τ..T, ‖G s‖ ^ 2 := by
    rw [← integral_prod _ hΦ_int.1]
    exact (hΦ_int.2.trans (mul_le_mul_of_nonneg_left (hFk2_le.trans hH_int_le)
      (by positivity))).trans_eq (by ring)
  refine ⟨W4, hW4_meas, hW4_low, (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr hderiv_int,
    ?_⟩
  rw [intervalIntegral.integral_of_le hτT]
  have hle_sum : ∫ t, ‖wkpDeriv1D (k + 3) (W4 t)‖ ^ 2 ∂μ ≤
      (∫ t, ‖W3 t‖ ^ 2 ∂μ) + ∫ t, (∫ ξ : ℝ, Φ (t, ξ)) ∂μ := by
    rw [← integral_add hW3_sq_int hΦ_int.1.integral_prod_left]
    exact integral_mono_ae hderiv_int hdom_int hderiv_sq_ae
  linarith [hle_sum, hW3_sq_bd, hΦ_total]

end ParabolicDuhamel

end TauCeti
