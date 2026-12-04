/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ModulatedGroup
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Real Local Zeta Functions: Functional Equation, Poles, and Residues

This module develops Tate's local zeta function $Z_{\mathbb{R}}(f, \varepsilon, s)$ for Schwartz
functions $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and parity $\varepsilon \in \mathrm{ZMod}\ 2$
on the $\mathbb{R}_{>0}$-modulated group $\mathbb{R}^\times$, establishing:

1. Absolute convergence, holomorphy, and tempered-distribution continuity on $\mathrm{Re}(s) > 0$,
   together with identification with the multiplicative Tamagawa Haar integral on
   $\mathbb{R}^\times$ and the Mellin transform of $t \mapsto f(t) + (-1)^\varepsilon f(-t)$.
2. Exact evaluations on the even and odd standard Gaussians $e^{-\pi x^2}$ and
   $x e^{-\pi x^2}$, giving $\Gamma_{\mathbb{R}}(s)$ and $\Gamma_{\mathbb{R}}(s + 1)$.
3. Tate's local functional equation
   $Z_{\mathbb{R}}(f, \varepsilon, s) = \rho_{\mathbb{R}}(\varepsilon, s)\,
   Z_{\mathbb{R}}(\widehat{f}, \varepsilon, 1 - s)$ and meromorphic continuation to $\mathbb{C}$.
4. Exact classification of simple poles ($\{-2k : k \in \mathbb{N}\}$ for $\varepsilon = 0$,
   $\{-(2k+1) : k \in \mathbb{N}\}$ for $\varepsilon = 1$) and closed-form residues both via
   $\mathrm{Res}\,\rho_{\mathbb{R}}$ and as derivatives at $0$:
   $\mathrm{Res}_{s = -2k} Z_{\mathbb{R}}(f, 0, s) = \frac{2}{(2k)!} f^{(2k)}(0)$ and
   $\mathrm{Res}_{s = -(2k+1)} Z_{\mathbb{R}}(f, 1, s) = \frac{2}{(2k+1)!} f^{(2k+1)}(0)$,
   together with nonvanishing Schwartz witnesses at every pole.

## Main definitions

* `NumberField.IdelicZeta.realMulTamagawaMeasure`: the multiplicative Tamagawa measure
  $dx / \lvert x \rvert$ on $\mathbb{R}^\times$.
* `NumberField.IdelicZeta.localZetaRealInt`: the defining integral of
  $Z_{\mathbb{R}}(f, \varepsilon, s)$ for $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.localZetaReal`: the global meromorphic continuation of
  $Z_{\mathbb{R}}(f, \varepsilon, s)$ to $\mathbb{C}$.
* `NumberField.IdelicZeta.localZetaRealCLM`, `localZetaRealDist`,
  `localZetaRealZeroResidueCLM`, `localZetaRealZeroResidueDist`,
  `localZetaRealOneResidueCLM`, `localZetaRealOneResidueDist`: continuous linear functionals and
  tempered-distribution realizations of $f \mapsto Z_{\mathbb{R}}(f, \varepsilon, s)$ and its
  residue functionals.

## Main results

* `NumberField.IdelicZeta.localZetaRealInt_eq_mulTamagawa`: equality with the multiplicative Haar
  integral over $\mathbb{R}^\times$.
* `NumberField.IdelicZeta.localZetaRealInt_functional_equation`: Tate's local functional equation
  on the strip $0 < \mathrm{Re}(s) < 1$.
* `NumberField.IdelicZeta.meromorphic_localZetaReal`: meromorphy of
  $Z_{\mathbb{R}}(f, \varepsilon, \cdot)$.
* `NumberField.IdelicZeta.residue_localZetaReal_zero_eq_iteratedDeriv`,
  `residue_localZetaReal_one_eq_iteratedDeriv`: closed-form derivative residue formulas.
* `NumberField.IdelicZeta.exists_meromorphicOrderAt_localZetaReal_zero_eq_neg_one_iff`,
  `exists_meromorphicOrderAt_localZetaReal_one_eq_neg_one_iff`: exact simple-pole locus over
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Contour
open scoped ContDiff FourierTransform LineDeriv NNReal ENNReal SchwartzMap

namespace NumberField.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Multiplicative Tamagawa Measure on `ℝˣ` -/

/-- `BorelSpace` instance for `ℝˣ` compatible with Mathlib's `Units.instMeasurableSpace`. -/
scoped instance instBorelSpaceUnitsReal : BorelSpace ℝˣ := ⟨by
  change MeasurableSpace.comap (Units.val : ℝˣ → ℝ) inferInstance = borel ℝˣ
  rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap, Units.isEmbedding_val₀.eq_induced]⟩

/-- The multiplicative Tamagawa measure `dμ_ℝ^× = dx / |x|` on `ℝˣ`, obtained by pulling back
the weighted Lebesgue measure `|x|⁻¹ dx` along `Units.val : ℝˣ → ℝ`. -/
def realMulTamagawaMeasure : Measure ℝˣ :=
  (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (|x|⁻¹)).comap (Units.val : ℝˣ → ℝ)

/-- Unfolding formula for `realMulTamagawaMeasure`. -/
theorem realMulTamagawaMeasure_def :
    realMulTamagawaMeasure =
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (|x|⁻¹)).comap (Units.val : ℝˣ → ℝ) := by
  rfl

/-- `Units.val : ℝˣ → ℝ` is a measurable embedding. -/
private lemma measurableEmbedding_units_val_real :
    MeasurableEmbedding (Units.val : ℝˣ → ℝ) := by
  have hopen : Topology.IsOpenEmbedding (Units.val : ℝˣ → ℝ) :=
    ⟨Units.isEmbedding_val₀, by
      have hrange : Set.range (Units.val : ℝˣ → ℝ) = {0}ᶜ := by
        ext x
        simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
      rw [hrange]
      exact isOpen_compl_singleton⟩
  exact hopen.measurableEmbedding

/-- Pushing `realMulTamagawaMeasure` forward along `Units.val : ℝˣ → ℝ` recovers the weighted
Lebesgue measure `|x|⁻¹ dx` on `ℝ` (since `{0}` has Lebesgue measure `0`). -/
theorem map_units_val_realMulTamagawaMeasure :
    realMulTamagawaMeasure.map (Units.val : ℝˣ → ℝ) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (|x|⁻¹)) := by
  have hemb := measurableEmbedding_units_val_real
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, realMulTamagawaMeasure_def,
    hemb.comap_apply, Set.image_preimage_eq_inter_range]
  have hrange : Set.range (Units.val : ℝˣ → ℝ) = {0}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
  rw [hrange, ← Set.sdiff_eq]
  have hzero : (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (|x|⁻¹)) {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ Real.volume_singleton]
  exact measure_sdiff_null hzero

/-- `realMulTamagawaMeasure` is left-multiplication invariant on `ℝˣ`. -/
instance isMulLeftInvariant_realMulTamagawaMeasure :
    Measure.IsMulLeftInvariant realMulTamagawaMeasure := by
  refine ⟨fun a ↦ ?_⟩
  have hemb := measurableEmbedding_units_val_real
  ext s hs
  have hmul_meas : Measurable (fun x : ℝˣ ↦ a * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [Measure.map_apply hmul_meas hs,
    realMulTamagawaMeasure_def, hemb.comap_apply, hemb.comap_apply]
  have himg : Units.val '' ((a * ·) ⁻¹' s) = ((a : ℝ) * ·) ⁻¹' (Units.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨a * u, hu, ?_⟩
      simp
    · rintro ⟨u, hu, hxu⟩
      refine ⟨a⁻¹ * u, by simpa using hu, ?_⟩
      have ha : (a : ℝ) ≠ 0 := a.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp [ha]
      linarith
  rw [himg]
  rw [withDensity_apply _ (hemb.measurableSet_image.mpr hs),
    withDensity_apply _ ((hemb.measurableSet_image.mpr hs).preimage (measurable_const_mul _))]
  have ha : (a : ℝ) ≠ 0 := a.ne_zero
  have hscale : Measure.map (fun x : ℝ ↦ (a : ℝ) * x) (volume : Measure ℝ) =
      ENNReal.ofReal |(a : ℝ)⁻¹| • (volume : Measure ℝ) := by
    ext t ht
    rw [Measure.map_apply (measurable_const_mul _) ht, smul_apply, smul_eq_mul]
    have hsm := Measure.addHaar_preimage_smul (μ := (volume : Measure ℝ)) ha t
    simpa only [smul_eq_mul, Module.finrank_self, pow_one] using hsm
  have hmeas_a : Measurable (fun z : ℝ ↦ ENNReal.ofReal |(a : ℝ)⁻¹ * z|⁻¹) :=
    ENNReal.measurable_ofReal.comp ((continuous_const.mul continuous_id).abs.measurable.inv)
  have hchange :
      ∫⁻ x in ((a : ℝ) * ·) ⁻¹' (Units.val '' s), ENNReal.ofReal |x|⁻¹ =
        ENNReal.ofReal |(a : ℝ)⁻¹| *
          ∫⁻ y in Units.val '' s, ENNReal.ofReal |(a : ℝ)⁻¹ * y|⁻¹ := by
    rw [← lintegral_indicator (hemb.measurableSet_image.mpr hs),
      ← lintegral_indicator ((hemb.measurableSet_image.mpr hs).preimage (measurable_const_mul _))]
    have hlin := lintegral_map (μ := (volume : Measure ℝ))
      (f := (Units.val '' s).indicator (fun z : ℝ ↦ ENNReal.ofReal |(a : ℝ)⁻¹ * z|⁻¹))
      (g := fun x : ℝ ↦ (a : ℝ) * x)
      (hmeas_a.indicator (hemb.measurableSet_image.mpr hs))
      (measurable_const_mul _)
    rw [hscale, lintegral_smul_measure, smul_eq_mul] at hlin
    rw [hlin]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (a : ℝ) * x ∈ Units.val '' s
    · have hx' : x ∈ (fun x : ℝ ↦ (a : ℝ) * x) ⁻¹' (Units.val '' s) := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, inv_mul_cancel_left₀ ha]
    · have hx' : x ∉ (fun x : ℝ ↦ (a : ℝ) * x) ⁻¹' (Units.val '' s) := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hchange, ← lintegral_const_mul _ hmeas_a]
  refine setLIntegral_congr_fun (hemb.measurableSet_image.mpr hs) fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, mul_inv, abs_inv, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_mul]

/-- Integrating any function `F : ℝ → ℂ` against `|x|⁻¹ dx` over `ℝ` equals integrating
`u ↦ F u` against `realMulTamagawaMeasure` over `ℝˣ`. -/
theorem integral_realMulTamagawaMeasure (F : ℝ → ℂ) :
    ∫ u : ℝˣ, F (u : ℝ) ∂realMulTamagawaMeasure =
      ∫ x : ℝ, (|x|⁻¹ : ℝ) • F x := by
  have hemb := measurableEmbedding_units_val_real
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x|⁻¹)) :=
    ENNReal.measurable_ofReal.comp continuous_abs.measurable.inv
  rw [← hemb.integral_map, map_units_val_realMulTamagawaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity)]

/-! ### Real Local Zeta Integral for `Re(s) > 0` -/

/-- The integrand of the real local zeta function `Z_ℝ(f, ε, s)` on `ℝ`:
`f(x) * |x|^(s - 1) * sgn(x)^ε.val`. -/
def realZetaIntegrand (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) (x : ℝ) : ℂ :=
  f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)

/-- Unfolding formula for `realZetaIntegrand`. -/
theorem realZetaIntegrand_def (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) (x : ℝ) :
    realZetaIntegrand f ε s x =
      f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val) := by
  rfl

/-- The defining integral of the real local zeta function `Z_ℝ(f, ε, s)` for `Re(s) > 0`:
`∫ x : ℝ, f(x) * |x|^(s - 1) * sgn(x)^ε.val dx`. -/
def localZetaRealInt (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) : ℂ :=
  ∫ x : ℝ, realZetaIntegrand f ε s x

/-- Unfolding formula for `localZetaRealInt`. -/
theorem localZetaRealInt_def (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaRealInt f ε s =
      ∫ x : ℝ, f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val) := by
  rfl

/-- Identification of `localZetaRealInt` with the multiplicative Tamagawa Haar integral over `ℝˣ`:
`Z_ℝ(f, ε, s) = ∫_{ℝˣ} f(u) * χ_{s,ε}(u) dμ_ℝ^×(u)`. -/
theorem localZetaRealInt_eq_mulTamagawa (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaRealInt f ε s =
      ∫ u : ℝˣ, f (u : ℝ) * (TauCeti.realUnitsCharacter s ε u : ℂ) ∂realMulTamagawaMeasure := by
  let F : ℝ → ℂ := fun x ↦ f x * (((|x| : ℝ) : ℂ) ^ s * (SignType.sign x : ℂ) ^ ε.val)
  have hfun : (fun u : ℝˣ ↦ f (u : ℝ) * (TauCeti.realUnitsCharacter s ε u : ℂ)) =
      fun u : ℝˣ ↦ F (u : ℝ) :=
    funext fun u ↦ by simp [F, TauCeti.coe_realUnitsCharacter_apply]
  rw [hfun, integral_realMulTamagawaMeasure F, localZetaRealInt_def]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have habs_ne : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr habs_pos.ne'
  simp only [F, Complex.real_smul, ofReal_inv]
  rw [sub_eq_add_neg, Complex.cpow_add _ _ habs_ne, Complex.cpow_neg, Complex.cpow_one]
  ring

/-- Helper: parity sign factor `(-1)^ε.val` for `x < 0`. -/
private lemma sign_neg_pow_zmod (ε : ZMod 2) {x : ℝ} (hx : x < 0) :
    (SignType.sign x : ℂ) ^ ε.val = (-1 : ℂ) ^ ε.val := by
  rw [sign_neg hx]
  simp

/-- Helper: parity sign factor `1` for `0 < x`. -/
private lemma sign_pos_pow_zmod (ε : ZMod 2) {x : ℝ} (hx : 0 < x) :
    (SignType.sign x : ℂ) ^ ε.val = 1 := by
  rw [sign_pos hx]
  simp

/-- The even/odd symmetrization `t ↦ f(t) + (-1)^ε * f(-t)` of a Schwartz function on `ℝ`. -/
private def realSymmetrize (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (t : ℝ) : ℂ :=
  f t + (-1 : ℂ) ^ ε.val * f (-t)

/-- Decay bound at `+∞` for `f : 𝓢(ℝ, ℂ)` on `ℝ`: `f =O[atTop] (· ^ (-a))`. -/
private lemma schwartz_real_isBigO_atTop (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (fun t : ℝ ↦ f t) =O[atTop] (· ^ (-a)) := by
  have h := (f.isBigO_cocompact_rpow (-a)).mono atTop_le_cocompact
  refine h.congr' (.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Real.norm_eq_abs, abs_of_pos ht]

/-- Decay bound at `+∞` for `t ↦ f(-t)`: `(fun t ↦ f (-t)) =O[atTop] (· ^ (-a))`. -/
private lemma schwartz_real_neg_isBigO_atTop (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (fun t : ℝ ↦ f (-t)) =O[atTop] (· ^ (-a)) := by
  have hneg_tend : Tendsto (fun t : ℝ ↦ -t) atTop (cocompact ℝ) :=
    tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
  have h := (f.isBigO_cocompact_rpow (-a)).comp_tendsto hneg_tend
  refine h.congr' (.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Real.norm_eq_abs, abs_of_pos ht]

/-- Decay bound at `+∞` for `realSymmetrize f ε`: `O(t ^ (-a))` for every `a : ℝ`. -/
private lemma realSymmetrize_isBigO_atTop (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (a : ℝ) :
    realSymmetrize f ε =O[atTop] (· ^ (-a)) := by
  have hf_neg : (fun t : ℝ ↦ (-1 : ℂ) ^ ε.val * f (-t)) =O[atTop] (· ^ (-a)) :=
    (Asymptotics.isBigO_const_mul_self _ _ _).trans (schwartz_real_neg_isBigO_atTop f a)
  exact (schwartz_real_isBigO_atTop f a).add hf_neg

/-- Boundedness near `0⁺` for any continuous function `g : ℝ → ℂ`: `g =O[𝓝[>] 0] (· ^ (-0))`. -/
private lemma continuous_isBigO_nhdsGT_zero {g : ℝ → ℂ} (hg : Continuous g) :
    g =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hlim.isBigO_one ℝ).congr' (.of_forall fun _ ↦ rfl) ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp

/-- Boundedness near `0⁺` for `realSymmetrize f ε`: `O(1)`. -/
private lemma realSymmetrize_isBigO_zero (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    realSymmetrize f ε =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) :=
  continuous_isBigO_nhdsGT_zero
    (f.continuous.add (continuous_const.mul (f.continuous.comp continuous_neg)))

/-- Local integrability of `realSymmetrize f ε` on `(0, ∞)`. -/
private lemma realSymmetrize_locallyIntegrableOn (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    LocallyIntegrableOn (realSymmetrize f ε) (Ioi 0) :=
  (f.continuous.add
    (continuous_const.mul (f.continuous.comp continuous_neg))).locallyIntegrable.locallyIntegrableOn
      _

/-- Integrability of `realZetaIntegrand f ε s` on `ℝ` for `0 < s.re`. -/
theorem integrable_realZetaIntegrand (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    Integrable (realZetaIntegrand f ε s) := by
  have hpos : IntegrableOn (realZetaIntegrand f ε s) (Ioi (0 : ℝ)) := by
    have hm : MellinConvergent (fun t : ℝ ↦ f t) s :=
      mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0)
        (f.continuous.locallyIntegrable.locallyIntegrableOn _)
        (schwartz_real_isBigO_atTop f (s.re + 1)) (by linarith)
        (continuous_isBigO_nhdsGT_zero f.continuous) hs
    refine hm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [realZetaIntegrand, abs_of_pos ht, sign_pos_pow_zmod ε ht, mul_one, smul_eq_mul]
    ring
  have hneg : IntegrableOn (realZetaIntegrand f ε s) (Iio (0 : ℝ)) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ realZetaIntegrand f ε s (-t)) (Ioi (0 : ℝ)) := by
      have hcont : Continuous (fun t : ℝ ↦ (-1 : ℂ) ^ ε.val * f (-t)) :=
        continuous_const.mul (f.continuous.comp continuous_neg)
      have hm : MellinConvergent (fun t : ℝ ↦ (-1 : ℂ) ^ ε.val * f (-t)) s :=
        mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0)
          (hcont.locallyIntegrable.locallyIntegrableOn _)
          ((Asymptotics.isBigO_const_mul_self _ _ _).trans
            (schwartz_real_neg_isBigO_atTop f (s.re + 1))) (by linarith)
          (continuous_isBigO_nhdsGT_zero hcont) hs
      refine hm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have hnt : -t < 0 := neg_lt_zero.mpr ht
      simp only [realZetaIntegrand, abs_neg, abs_of_pos ht, sign_neg_pow_zmod ε hnt, smul_eq_mul]
      ring
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    have hcomp' : IntegrableOn (realZetaIntegrand f ε s ∘ fun x : ℝ ↦ -x)
        ((fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ)) volume := by
      rwa [hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp'
  have hunion : IntegrableOn (realZetaIntegrand f ε s) (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) :=
    hneg.union hpos
  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h ▸ le_rfl, h ▸ le_rfl⟩⟩
    rw [ae_eq_univ, hcompl]
    exact Real.volume_singleton
  rw [← integrableOn_univ]
  exact hunion.congr_set_ae hae.symm

/-- **Mellin representation of `localZetaRealInt`**: for `0 < s.re`,
`Z_ℝ(f, ε, s) = mellin (t ↦ f(t) + (-1)^ε * f(-t)) s`. -/
theorem localZetaRealInt_eq_mellin (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    localZetaRealInt f ε s = mellin (fun t : ℝ ↦ f t + (-1 : ℂ) ^ ε.val * f (-t)) s := by
  have hint := integrable_realZetaIntegrand f ε hs
  rw [localZetaRealInt, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint]
  have hcompl_eq : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := by ext x; simp
  rw [hcompl_eq]
  have hneg_int : ∫ x in Iic (0 : ℝ), realZetaIntegrand f ε s x =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ ε.val * f (-t)) := by
    have h1 : ∫ x in Iic (0 : ℝ), realZetaIntegrand f ε s x =
        ∫ x in Iio (0 : ℝ), realZetaIntegrand f ε s x :=
      integral_Iic_eq_integral_Iio
    have h2 : ∫ x in Iio (0 : ℝ), realZetaIntegrand f ε s x =
        ∫ t in Ioi (0 : ℝ), realZetaIntegrand f ε s (-t) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
      have hcomp := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (realZetaIntegrand f ε s) (Iio (0 : ℝ))
      rw [hpre] at hcomp
      exact hcomp.symm
    rw [h1, h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hnt : -t < 0 := neg_lt_zero.mpr ht
    simp only [realZetaIntegrand, abs_neg, abs_of_pos ht, sign_neg_pow_zmod ε hnt]
    ring
  have hpos_int : ∫ x in Ioi (0 : ℝ), realZetaIntegrand f ε s x =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * f t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [realZetaIntegrand, abs_of_pos ht, sign_pos_pow_zmod ε ht, mul_one]
    ring
  have hpos_i : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f t) (Ioi (0 : ℝ)) := by
    refine hint.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [realZetaIntegrand, abs_of_pos ht, sign_pos_pow_zmod ε ht, mul_one]
    ring
  have hneg_i : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ ε.val * f (-t)))
      (Ioi (0 : ℝ)) := by
    have hIio : IntegrableOn (realZetaIntegrand f ε s) (Iio (0 : ℝ)) := hint.integrableOn
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    have hcomp : IntegrableOn (fun t : ℝ ↦ realZetaIntegrand f ε s (-t)) (Ioi (0 : ℝ)) := by
      have h := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hIio
      rwa [hpre] at h
    refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hnt : -t < 0 := neg_lt_zero.mpr ht
    simp only [realZetaIntegrand, abs_neg, abs_of_pos ht, sign_neg_pow_zmod ε hnt]
    ring
  rw [hpos_int, hneg_int, ← integral_add hpos_i hneg_i, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- `localZetaRealInt f ε` is complex-differentiable at every `s` with `0 < s.re`. -/
theorem differentiableAt_localZetaRealInt (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (localZetaRealInt f ε) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableAt ℂ (mellin (realSymmetrize f ε)) s :=
    mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0)
      (realSymmetrize_locallyIntegrableOn f ε)
      (realSymmetrize_isBigO_atTop f ε (s.re + 1)) (by linarith)
      (realSymmetrize_isBigO_zero f ε) hs
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact localZetaRealInt_eq_mellin f ε hz

/-- `localZetaRealInt f ε` is analytic at every `s` with `0 < s.re`. -/
theorem analyticAt_localZetaRealInt (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (localZetaRealInt f ε) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_ (hopen.mem_nhds hs)
  intro z hz
  exact (differentiableAt_localZetaRealInt f ε hz).differentiableWithinAt

/-- Linearity of `localZetaRealInt` in `f` (addition). -/
theorem localZetaRealInt_add (f g : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    localZetaRealInt (f + g) ε s = localZetaRealInt f ε s + localZetaRealInt g ε s := by
  rw [localZetaRealInt, localZetaRealInt, localZetaRealInt,
    ← integral_add (integrable_realZetaIntegrand f ε hs) (integrable_realZetaIntegrand g ε hs)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [realZetaIntegrand, add_mul]

/-- Linearity of `localZetaRealInt` in `f` (scalar multiplication). -/
theorem localZetaRealInt_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaRealInt (c • f) ε s = c * localZetaRealInt f ε s := by
  rw [localZetaRealInt_def, localZetaRealInt_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_assoc]

/-- Continuity of `f ↦ localZetaRealInt f ε s` as a continuous linear functional `𝓢(ℝ, ℂ) →L[ℂ] ℂ`
for every `0 < s.re`. -/
def localZetaRealIntCLM (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f ↦ localZetaRealInt f ε s)
    (fun f g ↦ localZetaRealInt_add f g ε hs)
    (fun c f ↦ localZetaRealInt_smul c f ε s) ?_
  set N : ℕ := Nat.ceil s.re + 2
  have hN : s.re + 1 < (N : ℝ) := by
    have hceil : s.re ≤ (Nat.ceil s.re : ℝ) := Nat.le_ceil s.re
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hweight_int : Integrable (fun x : ℝ ↦ |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) := by
    have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) (Ioi 0) := by
      have hm : MellinConvergent (fun t : ℝ ↦ (((1 + t) ^ (-(N : ℝ)) : ℝ) : ℂ)) s := by
        refine mellinConvergent_of_isBigO_rpow (a := (N : ℝ)) (b := 0) ?_ ?_ (by linarith) ?_ hs
        · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
          refine Complex.continuous_ofReal.comp_continuousOn ?_
          refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
          have ht0 : 0 < t := ht
          exact (continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by change 1 + t ≠ 0; linarith))
        · rw [Asymptotics.isBigO_iff]
          refine ⟨1, ?_⟩
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_neg ht.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht _)
            (Real.rpow_le_rpow ht.le (by linarith) (Nat.cast_nonneg N))
        · rw [Asymptotics.isBigO_iff]
          refine ⟨1, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := ht
          rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.rpow_neg (by positivity)]
          have h1 : (1 : ℝ) ≤ (1 + t) ^ (N : ℝ) :=
            Real.one_le_rpow (by linarith) (Nat.cast_nonneg N)
          simpa using inv_le_one_of_one_le₀ h1
      have hnorm : IntegrableOn
          (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) • (((1 + t) ^ (-(N : ℝ)) : ℝ) : ℂ)‖) (Ioi 0) :=
        Integrable.norm hm
      refine hnorm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht0 : 0 < t := ht
      have hnn : 0 ≤ (1 + t) ^ (-(N : ℝ)) := Real.rpow_nonneg (by linarith) _
      simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re,
        Complex.norm_real, abs_of_pos ht0, Real.norm_of_nonneg hnn]
    have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) (Iio 0) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
      have hcomp : IntegrableOn
          ((fun x : ℝ ↦ |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) ∘ fun x : ℝ ↦ -x)
          ((fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ)) volume := by
        rw [hpre]
        simpa [Function.comp_def, abs_neg] using hpos
      exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
    have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
        ext x
        simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h ▸ le_rfl, h ▸ le_rfl⟩⟩
      rw [ae_eq_univ, hcompl]
      exact Real.volume_singleton
    rw [← integrableOn_univ]
    exact (hneg.union hpos).congr_set_ae hae.symm
  refine ⟨Finset.Iic (N, 0),
    2 ^ N * ∫ x : ℝ, |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ)),
    by positivity, fun f ↦ ?_⟩
  rw [localZetaRealInt]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ᵐ x : ℝ, ‖realZetaIntegrand f ε s x‖ ≤
      (|x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) *
        (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have h1 : ‖f x‖ ≤ (1 + |x|) ^ (-(N : ℝ)) *
        (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity),
        Real.rpow_natCast]
      have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
        (k := N) (n := 0) le_rfl le_rfl f x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsem
      exact hsem
    have hsgn : ‖(SignType.sign x : ℂ) ^ ε.val‖ = 1 := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [sign_neg_pow_zmod ε h]; simp
      · rw [sign_pos_pow_zmod ε h]; simp
    have habs_pos : 0 < |x| := abs_pos.mpr hx
    simp only [realZetaIntegrand, norm_mul, hsgn, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, sub_re, one_re]
    calc ‖f x‖ * |x| ^ (s.re - 1)
        ≤ ((1 + |x|) ^ (-(N : ℝ)) *
            (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)) *
            |x| ^ (s.re - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ)) *
            (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by ring
  calc ∫ x : ℝ, ‖realZetaIntegrand f ε s x‖
      ≤ ∫ x : ℝ, (|x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) *
          (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) :=
        integral_mono_ae (integrable_realZetaIntegrand f ε hs).norm (hweight_int.mul_const _) hpt
    _ = (2 ^ N * ∫ x : ℝ, |x| ^ (s.re - 1) * (1 + |x|) ^ (-(N : ℝ))) *
          (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
        rw [integral_mul_const]; ring

/-- Applying `localZetaRealIntCLM ε hs` to `f` gives `localZetaRealInt f ε s`. -/
@[simp]
theorem localZetaRealIntCLM_apply (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealIntCLM ε hs f = localZetaRealInt f ε s := by
  rfl

/-- Tempered distribution `Z_ℝ(·, ε, s) ∈ 𝓢'(ℝ, ℂ)` for `0 < s.re`. -/
def localZetaRealIntDist (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaRealIntCLM ε hs)

/-- Evaluating `localZetaRealIntDist ε hs` at `f` gives `localZetaRealInt f ε s`. -/
@[simp]
theorem localZetaRealIntDist_apply (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealIntDist ε hs f = localZetaRealInt f ε s := by
  rfl

/-! ### Standard Even and Odd Gaussians on `ℝ` -/

/-- The standard even real Gaussian `g₀(x) = exp(-π x²)` in `𝓢(ℝ, ℂ)`. -/
def gaussianRealEven : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simp [Real.pi_pos])

/-- Value of `gaussianRealEven` at `x : ℝ`. -/
@[simp]
theorem gaussianRealEven_apply (x : ℝ) :
    gaussianRealEven x = cexp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  rw [gaussianRealEven, SchwartzMap.gaussian_apply]
  congr 1
  simp only [Real.norm_eq_abs, ← ofReal_pow, sq_abs]

/-- `gaussianRealEven` is fixed by the inverse Fourier transform: `𝓕⁻ g₀ = g₀`. -/
@[simp]
theorem fourierInv_gaussianRealEven : 𝓕⁻ gaussianRealEven = gaussianRealEven := by
  ext x
  rw [gaussianRealEven, SchwartzMap.fourierInv_gaussian, SchwartzMap.gaussian_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hpi, one_cpow, one_mul, show -(Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
    -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 by field_simp [hpi]]

/-- The standard odd real Gaussian `g₁(x) = x * exp(-π x²)` in `𝓢(ℝ, ℂ)`. -/
def gaussianRealOdd : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) gaussianRealEven

/-- Value of `gaussianRealOdd` at `x : ℝ`. -/
@[simp]
theorem gaussianRealOdd_apply (x : ℝ) :
    gaussianRealOdd x = (x : ℂ) * cexp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  have htg : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := by fun_prop
  rw [gaussianRealOdd, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
    gaussianRealEven_apply]

/-- Derivative of `gaussianRealEven`: `∂₁ g₀ = -2π g₁`. -/
theorem lineDerivOp_gaussianRealEven :
    ∂_{(1 : ℝ)} gaussianRealEven = (-(2 * (Real.pi : ℂ))) • gaussianRealOdd := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
    smul_apply, smul_eq_mul, gaussianRealOdd_apply]
  have hfun : (gaussianRealEven : ℝ → ℂ) = fun t : ℝ ↦ cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) :=
    funext gaussianRealEven_apply
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
      (cexp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * (-(Real.pi : ℂ) * (2 * (x : ℂ)))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ) ^ 1 * 1) x := h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ ↦ -(Real.pi : ℂ) * (t : ℂ) ^ 2)
        (-(Real.pi : ℂ) * (2 * (x : ℂ))) x := by
      simpa using h2.const_mul (-(Real.pi : ℂ))
    exact h3.cexp
  rw [hd.deriv]
  ring

/-- Inverse Fourier transform of `gaussianRealOdd`: `𝓕⁻ g₁ = i · g₁`. -/
@[simp]
theorem fourierInv_gaussianRealOdd : 𝓕⁻ gaussianRealOdd = I • gaussianRealOdd := by
  ext x
  have h1 := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ 𝓕⁻ φ x) lineDerivOp_gaussianRealEven
  have hiter := SchwartzMap.fourierInv_iterate_lineDerivOp_apply gaussianRealEven (1 : ℝ) 1 x
  simp only [Function.iterate_one, pow_one, RCLike.inner_apply, conj_trivial, one_mul,
    smul_eq_mul] at hiter
  rw [hiter, fourierInv_gaussianRealEven,
    show 𝓕⁻ ((-(2 * (Real.pi : ℂ))) • gaussianRealOdd) x =
      (-(2 * (Real.pi : ℂ))) * 𝓕⁻ gaussianRealOdd x by
        simp [FourierTransform.fourierInv_smul]] at h1
  rw [gaussianRealEven_apply] at h1
  rw [smul_apply, smul_eq_mul, gaussianRealOdd_apply]
  have h2pi : -(2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ h2pi
  rw [← h1]
  ring

/-- Helper: Mellin transform of `t ↦ exp(-π t²)` equals `(1/2) * Gammaℝ s` for `0 < s.re`. -/
private lemma mellin_gaussianRealEven {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) s = (2 : ℂ)⁻¹ * Gammaℝ s := by
  let g : ℝ → ℂ := fun v ↦ (Real.exp (-(Real.pi * v)) : ℂ)
  have hfun : (fun t : ℝ ↦ cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) = fun t : ℝ ↦ g (t ^ (2 : ℝ)) := by
    ext t
    simp only [g, Real.rpow_two, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_pow]
    ring_nf
  have hpi : mellin g (s / 2) =
      (Real.pi : ℂ) ^ (-(s / 2)) • mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (s / 2) := by
    simpa [g] using mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (s / 2) Real.pi_pos
  rw [hfun, mellin_comp_rpow, ofReal_ofNat, hpi]
  have hs2 : 0 < (s / 2).re := by
    rw [div_ofNat_re]
    linarith
  have hm_exp : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (s / 2) = Gamma (s / 2) := by
    rw [Gamma_eq_integral hs2, GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [mul_comm]
  rw [hm_exp, Gammaℝ_def, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul, ofReal_inv,
    ofReal_ofNat, smul_eq_mul, neg_div]

/-- Evaluation of `localZetaRealInt` on `gaussianRealEven` at `ε = 0`:
`Z_ℝ(g₀, 0, s) = Gammaℝ s` for `0 < s.re`. -/
theorem localZetaRealInt_gaussianRealEven {s : ℂ} (hs : 0 < s.re) :
    localZetaRealInt gaussianRealEven 0 s = Gammaℝ s := by
  rw [localZetaRealInt_eq_mellin gaussianRealEven 0 hs]
  have hsym :
      (fun t : ℝ ↦ gaussianRealEven t + (-1 : ℂ) ^ (0 : ZMod 2).val * gaussianRealEven (-t)) =
      fun t : ℝ ↦ (2 : ℂ) • cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) := by
    ext t
    simp only [ZMod.val_zero, pow_zero, one_mul, gaussianRealEven_apply, ofReal_neg, neg_sq,
      smul_eq_mul]
    ring
  rw [hsym, mellin_const_smul, smul_eq_mul, mellin_gaussianRealEven hs]
  ring

/-- Evaluation of `localZetaRealInt` on `gaussianRealOdd` at `ε = 1`:
`Z_ℝ(g₁, 1, s) = Gammaℝ (s + 1)` for `0 < s.re`. -/
theorem localZetaRealInt_gaussianRealOdd {s : ℂ} (hs : 0 < s.re) :
    localZetaRealInt gaussianRealOdd 1 s = Gammaℝ (s + 1) := by
  rw [localZetaRealInt_eq_mellin gaussianRealOdd 1 hs]
  have hsym :
      (fun t : ℝ ↦ gaussianRealOdd t + (-1 : ℂ) ^ (1 : ZMod 2).val * gaussianRealOdd (-t)) =
      fun t : ℝ ↦ (2 : ℂ) • ((t : ℂ) ^ (1 : ℂ) • cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) := by
    ext t
    simp only [ZMod.val_one, pow_one, gaussianRealOdd_apply, ofReal_neg, neg_sq, smul_eq_mul,
      cpow_one]
    ring
  rw [hsym, mellin_const_smul, mellin_cpow_smul, smul_eq_mul,
    mellin_gaussianRealEven (by simp; linarith)]
  ring

/-! ### Tate's Bilinear Symmetry and Real Local Functional Equation -/

private lemma integral_mul_fourierInv_comp_mul (f g : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    ∫ x : ℝ, f x * (𝓕⁻ g) (t * x) = ∫ x : ℝ, g x * (𝓕⁻ f) (t * x) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht))
  let gt : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
  have hgt_apply : ∀ x : ℝ, gt x = g (t⁻¹ * x) := fun x ↦ by simp [gt, e, smul_eq_mul]
  have hFgt : ∀ y : ℝ, (𝓕⁻ gt) y = ((|t| : ℝ) : ℂ) * (𝓕⁻ g) (t * y) := by
    intro y
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq, Real.fourierInv_eq]
    have hsub : ∫ v : ℝ, Real.fourierChar (inner ℝ v y) • gt v =
        ∫ v : ℝ, Real.fourierChar (inner ℝ v y) • g (t⁻¹ * v) :=
      integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [hgt_apply])
    rw [hsub]
    have hchg := Measure.integral_comp_mul_left (g := fun u : ℝ ↦
      Real.fourierChar (inner ℝ (t * u) y) • g u) t⁻¹
    have hmul : (fun v : ℝ ↦ Real.fourierChar (inner ℝ v y) • g (t⁻¹ * v)) =
        fun v : ℝ ↦ (fun u : ℝ ↦ Real.fourierChar (inner ℝ (t * u) y) • g u) (t⁻¹ * v) := by
      ext v; dsimp only; rw [mul_inv_cancel_left₀ ht]
    rw [hmul, hchg, inv_inv, Complex.real_smul]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring_nf
  have h1 : ∫ x : ℝ, f x * (𝓕⁻ g) (t * x) =
      ((|t|⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, (𝓕⁻ gt) x * f x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hFgt x, ofReal_inv]
    have ht_abs : ((|t| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)
    field_simp [ht_abs]
  rw [h1, SchwartzMap.integral_fourierInv_mul_eq gt f]
  have h2 : ∫ x : ℝ, gt x * (𝓕⁻ f) x = ∫ x : ℝ, g (t⁻¹ * x) * (𝓕⁻ f) x :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hgt_apply])
  rw [h2]
  have h3 := Measure.integral_comp_mul_left (g := fun u : ℝ ↦ g u * (𝓕⁻ f) (t * u)) t⁻¹
  have h4 : (fun x : ℝ ↦ g (t⁻¹ * x) * (𝓕⁻ f) x) =
      fun x : ℝ ↦ (fun u : ℝ ↦ g u * (𝓕⁻ f) (t * u)) (t⁻¹ * x) := by
    ext x; dsimp only; rw [mul_inv_cancel_left₀ ht]
  rw [h4, h3, inv_inv, Complex.real_smul, ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)), one_mul]

private lemma realZeta_rescale_integrand (φ ψ : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ)
    {x t : ℝ} (hx : x ≠ 0) :
    ((|x| : ℝ) : ℂ) * (realZetaIntegrand φ ε s x * realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) (t * x)) =
      (((|t| : ℝ) : ℂ) ^ (-s) * (SignType.sign t : ℂ) ^ ε.val) * (φ x * (𝓕⁻ ψ) (t * x)) := by
  simp only [realZetaIntegrand, abs_mul, ofReal_mul, sub_sub_cancel_left]
  rw [Complex.mul_cpow_ofReal_nonneg (abs_nonneg t) (abs_nonneg x), sign_mul,
    SignType.coe_mul, mul_pow]
  have hx_ne : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)
  have hpowx : ((|x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) * ((|x| : ℝ) : ℂ) ^ (-s)) = 1 := by
    rw [← Complex.cpow_add _ _ hx_ne, show s - 1 + -s = -(1 : ℂ) by ring,
      Complex.cpow_neg, Complex.cpow_one, mul_inv_cancel₀ hx_ne]
  have hsgnx : (SignType.sign x : ℂ) ^ ε.val * (SignType.sign x : ℂ) ^ ε.val = 1 := by
    rcases lt_or_gt_of_ne hx with h | h
    · rw [sign_neg_pow_zmod ε h, ← mul_pow]; simp
    · rw [sign_pos_pow_zmod ε h]; simp
  calc
    ((|x| : ℝ) : ℂ) * (φ x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val) *
        ((𝓕⁻ ψ) (t * x) * ((((|t| : ℝ) : ℂ) ^ (-s) * ((|x| : ℝ) : ℂ) ^ (-s)) *
          ((SignType.sign t : ℂ) ^ ε.val * (SignType.sign x : ℂ) ^ ε.val))))
      = (((|t| : ℝ) : ℂ) ^ (-s) * (SignType.sign t : ℂ) ^ ε.val) *
          (φ x * (𝓕⁻ ψ) (t * x)) *
          (((|x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) * ((|x| : ℝ) : ℂ) ^ (-s))) *
          ((SignType.sign x : ℂ) ^ ε.val * (SignType.sign x : ℂ) ^ ε.val) := by ring
    _ = (((|t| : ℝ) : ℂ) ^ (-s) * (SignType.sign t : ℂ) ^ ε.val) *
          (φ x * (𝓕⁻ ψ) (t * x)) := by rw [hpowx, hsgnx, mul_one, mul_one]

private lemma integrable_realZeta_bilinear_joint (φ ψ : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun p : ℝ × ℝ ↦
      (((|p.2| : ℝ) : ℂ) ^ (-s) * (SignType.sign p.2 : ℂ) ^ ε.val) *
        (φ p.1 * (𝓕⁻ ψ) (p.2 * p.1))) (volume.prod volume) := by
  have hs1' : 0 < (1 - s).re := by simp; linarith
  have hφ := integrable_realZetaIntegrand φ ε hs0
  have hψ := integrable_realZetaIntegrand (𝓕⁻ ψ) ε hs1'
  have hsign_meas : Measurable (fun y : ℝ ↦ (SignType.sign y : ℂ) ^ ε.val) := by
    have heq : (fun y : ℝ ↦ (SignType.sign y : ℂ) ^ ε.val) =
        fun y : ℝ ↦ if y < 0 then (-1 : ℂ) ^ ε.val else if 0 < y then (1 : ℂ) ^ ε.val
          else (0 : ℂ) ^ ε.val := by
      ext y
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [h, sign_neg h]
      · simp [sign_zero]
      · simp [h, not_lt.mpr h.le, sign_pos h]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (((|p.2| : ℝ) : ℂ) ^ (-s) * (SignType.sign p.2 : ℂ) ^ ε.val) *
        (φ p.1 * (𝓕⁻ ψ) (p.2 * p.1))) (volume.prod volume) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const
          (-s)).aestronglyMeasurable.comp_snd
      · exact (hsign_meas.comp measurable_snd).aestronglyMeasurable
    · exact (φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((𝓕⁻ ψ).continuous.comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hcomp := (hψ.comp_mul_right' hx).const_mul (((|x| : ℝ) : ℂ) * realZetaIntegrand φ ε s x)
    refine hcomp.congr ?_
    filter_upwards with t
    rw [mul_assoc]
    exact realZeta_rescale_integrand φ ψ ε s hx
  · have hnorm_eq : (fun x : ℝ ↦ ∫ t : ℝ,
        ‖(((|t| : ℝ) : ℂ) ^ (-s) * (SignType.sign t : ℂ) ^ ε.val) *
          (φ x * (𝓕⁻ ψ) (t * x))‖) =ᵐ[volume]
        fun x : ℝ ↦ ‖realZetaIntegrand φ ε s x‖ *
          ∫ y : ℝ, ‖realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y‖ := by
      have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      have hchg := Measure.integral_comp_mul_right
        (g := fun y : ℝ ↦ ‖realZetaIntegrand φ ε s x‖ * ‖realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y‖) x
      rw [← integral_const_mul]
      have hsc : ∫ y : ℝ, ‖realZetaIntegrand φ ε s x‖ * ‖realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y‖ =
          |x| * ∫ t : ℝ, ‖realZetaIntegrand φ ε s x‖ *
            ‖realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) (t * x)‖ := by
        rw [hchg, smul_eq_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hx), one_mul]
      rw [hsc, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with t
      have hres := congrArg norm (realZeta_rescale_integrand φ ψ ε s hx (t := t))
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs] using hres.symm
    exact (hφ.norm.mul_const _).congr hnorm_eq.symm

/-- **Tate's real bilinear symmetry**: for `f, g ∈ 𝓢(ℝ, ℂ)` and `0 < s.re < 1`,
`Z_ℝ(f, ε, s) * Z_ℝ(𝓕⁻ g, ε, 1 - s) = Z_ℝ(g, ε, s) * Z_ℝ(𝓕⁻ f, ε, 1 - s)`. -/
theorem localZetaRealInt_bilinear_symm (f g : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localZetaRealInt f ε s * localZetaRealInt (𝓕⁻ g) ε (1 - s) =
      localZetaRealInt g ε s * localZetaRealInt (𝓕⁻ f) ε (1 - s) := by
  suffices hsym : ∀ (φ ψ : 𝓢(ℝ, ℂ)),
      localZetaRealInt φ ε s * localZetaRealInt (𝓕⁻ ψ) ε (1 - s) =
        ∫ t : ℝ, (((|t| : ℝ) : ℂ) ^ (-s) * (SignType.sign t : ℂ) ^ ε.val) *
          ∫ x : ℝ, φ x * (𝓕⁻ ψ) (t * x) by
    rw [hsym f g, hsym g f]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht
    rw [integral_mul_fourierInv_comp_mul f g ht]
  intro φ ψ
  rw [localZetaRealInt, localZetaRealInt, ← integral_mul_const]
  have hprod :
      (∫ x : ℝ, realZetaIntegrand φ ε s x * ∫ y : ℝ, realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y) =
      ∫ x : ℝ, ∫ y : ℝ, realZetaIntegrand φ ε s x * realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [integral_const_mul])
  rw [hprod]
  have hinner : ∀ᵐ x : ℝ,
      (∫ y : ℝ, realZetaIntegrand φ ε s x * realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y) =
        ∫ t : ℝ, (((|t| : ℝ) : ℂ) ^ (-s) * (SignType.sign t : ℂ) ^ ε.val) *
          (φ x * (𝓕⁻ ψ) (t * x)) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hchg := Measure.integral_comp_mul_right
      (g := fun y : ℝ ↦ realZetaIntegrand φ ε s x * realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y) x
    have hsc : ∫ y : ℝ, realZetaIntegrand φ ε s x * realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) y =
        |x| • ∫ t : ℝ, realZetaIntegrand φ ε s x * realZetaIntegrand (𝓕⁻ ψ) ε (1 - s) (t * x) := by
      rw [hchg, smul_smul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hx), one_smul]
    rw [hsc, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards with t
    simpa only [Complex.real_smul] using realZeta_rescale_integrand φ ψ ε s hx (t := t)
  rw [integral_congr_ae hinner,
    integral_integral_swap (integrable_realZeta_bilinear_joint φ ψ ε hs0 hs1)]
  exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [integral_const_mul])

/-- **Tate's real local functional equation** on the critical strip `0 < s.re < 1`:
`Z_ℝ(f, ε, s) = ρ_ℝ(ε, s) * Z_ℝ(𝓕⁻ f, ε, 1 - s)`. -/
theorem localZetaRealInt_functional_equation (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localZetaRealInt f ε s = rhoReal ε s * localZetaRealInt (𝓕⁻ f) ε (1 - s) := by
  have hs1' : 0 < (1 - s).re := by simp; linarith
  have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases hε ε with rfl | rfl
  · have hsym := localZetaRealInt_bilinear_symm f gaussianRealEven 0 hs0 hs1
    rw [fourierInv_gaussianRealEven, localZetaRealInt_gaussianRealEven hs0,
      localZetaRealInt_gaussianRealEven hs1'] at hsym
    have hne : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs1'
    rw [rhoReal_zero, rhoRealEven_def]
    field_simp [hne]
    linear_combination hsym
  · have hsym := localZetaRealInt_bilinear_symm f gaussianRealOdd 1 hs0 hs1
    rw [fourierInv_gaussianRealOdd, localZetaRealInt_smul,
      localZetaRealInt_gaussianRealOdd hs0, localZetaRealInt_gaussianRealOdd hs1'] at hsym
    have h2s : (1 - s) + 1 = 2 - s := by ring
    rw [h2s] at hsym
    have hne : Gammaℝ (2 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [rhoReal_one, rhoRealOdd_def]
    field_simp [hne]
    calc
      localZetaRealInt f 1 s * Gammaℝ (2 - s)
        = (-I) * (localZetaRealInt f 1 s * (I * Gammaℝ (2 - s))) := by
            have : (-I) * I = 1 := by simp
            linear_combination -(localZetaRealInt f 1 s * Gammaℝ (2 - s)) * this
      _ = -(I * Gammaℝ (s + 1) * localZetaRealInt (𝓕⁻ f) 1 (1 - s)) := by
            rw [hsym]; ring

/-! ### Global Meromorphic Continuation of `Z_ℝ(f, ε, s)` -/

/-- The meromorphic continuation `Z_ℝ(f, ε, s)` of the real local zeta function to all of `ℂ`,
defined by the convergent integral on `Re(s) > 0` and by `ρ_ℝ(ε, s) * Z_ℝ(𝓕⁻ f, ε, 1 - s)` on
`Re(s) ≤ 0`. -/
def localZetaReal (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) : ℂ :=
  if 0 < s.re then localZetaRealInt f ε s else rhoReal ε s * localZetaRealInt (𝓕⁻ f) ε (1 - s)

/-- Unfolding formula for `localZetaReal`. -/
theorem localZetaReal_def (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaReal f ε s =
      if 0 < s.re then localZetaRealInt f ε s
      else rhoReal ε s * localZetaRealInt (𝓕⁻ f) ε (1 - s) := by
  rfl

/-- On `0 < s.re`, `localZetaReal f ε s` equals the convergent integral `localZetaRealInt f ε s`. -/
theorem localZetaReal_eq_int_of_re_pos (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    localZetaReal f ε s = localZetaRealInt f ε s := by
  simp [localZetaReal, hs]

/-- On the entire half-plane `s.re < 1`, `localZetaReal f ε s = ρ_ℝ(ε, s) * Z_ℝ(𝓕⁻ f, ε, 1 - s)`. -/
theorem localZetaReal_eq_rho_mul_int_of_re_lt_one (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs : s.re < 1) :
    localZetaReal f ε s = rhoReal ε s * localZetaRealInt (𝓕⁻ f) ε (1 - s) := by
  by_cases hpos : 0 < s.re
  · rw [localZetaReal_eq_int_of_re_pos f ε hpos]
    exact localZetaRealInt_functional_equation f ε hpos hs
  · simp [localZetaReal, hpos]

/-- `localZetaReal f ε` is analytic on `0 < s.re`. -/
theorem analyticAt_localZetaReal_of_re_pos (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (localZetaReal f ε) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (analyticAt_localZetaRealInt f ε hs).congr ?_
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact (localZetaReal_eq_int_of_re_pos f ε hz).symm

/-- Near any `s` with `s.re < 1`, `localZetaReal f ε` agrees with
`z ↦ rhoReal ε z * localZetaRealInt (𝓕⁻ f) ε (1 - z)`. -/
theorem localZetaReal_eventuallyEq_rho_mul_int {s : ℂ} (hs : s.re < 1) (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    localZetaReal f ε =ᶠ[𝓝 s] fun z : ℂ ↦ rhoReal ε z * localZetaRealInt (𝓕⁻ f) ε (1 - z) := by
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact localZetaReal_eq_rho_mul_int_of_re_lt_one f ε hz

/-- `z ↦ localZetaRealInt (𝓕⁻ f) ε (1 - z)` is analytic at every `s` with `s.re < 1`. -/
theorem analyticAt_localZetaRealInt_fourierInv_one_sub (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ ↦ localZetaRealInt (𝓕⁻ f) ε (1 - z)) s :=
  (analyticAt_localZetaRealInt (𝓕⁻ f) ε (by simp; linarith)).comp
    (analyticAt_const.sub analyticAt_id)

/-- **Meromorphy of `Z_ℝ(f, ε, ·)`**: for every `f ∈ 𝓢(ℝ, ℂ)` and `ε ∈ ZMod 2`,
`localZetaReal f ε` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_localZetaReal (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    Meromorphic (localZetaReal f ε) := by
  intro s
  by_cases hs : 0 < s.re
  · exact (analyticAt_localZetaReal_of_re_pos f ε hs).meromorphicAt
  · have hs1 : s.re < 1 := by linarith
    have hm : MeromorphicAt (fun z : ℂ ↦ rhoReal ε z * localZetaRealInt (𝓕⁻ f) ε (1 - z)) s :=
      (meromorphic_rhoReal ε s).mul
        (analyticAt_localZetaRealInt_fourierInv_one_sub f ε hs1).meromorphicAt
    exact hm.congr ((localZetaReal_eventuallyEq_rho_mul_int hs1 f ε).symm.filter_mono
      nhdsWithin_le_nhds)

/-- **Global real local functional equation**: away from the poles and zeros of `rhoReal ε`,
`Z_ℝ(f, ε, s) = ρ_ℝ(ε, s) * Z_ℝ(𝓕⁻ f, ε, 1 - s)`. -/
theorem localZetaReal_functional_equation (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (h1 : if ε = 0 then Gammaℝ s ≠ 0 else Gammaℝ (s + 1) ≠ 0)
    (h2 : if ε = 0 then Gammaℝ (1 - s) ≠ 0 else Gammaℝ (2 - s) ≠ 0) :
    localZetaReal f ε s = rhoReal ε s * localZetaReal (𝓕⁻ f) ε (1 - s) := by
  by_cases hs1 : s.re < 1
  · rw [localZetaReal_eq_rho_mul_int_of_re_lt_one f ε hs1,
      localZetaReal_eq_int_of_re_pos (𝓕⁻ f) ε (by simp; linarith)]
  · have hs0 : 0 < s.re := by linarith
    have h1s : (1 - s).re < 1 := by simp; linarith
    rw [localZetaReal_eq_rho_mul_int_of_re_lt_one (𝓕⁻ f) ε h1s, sub_sub_cancel]
    have hinv : localZetaRealInt (𝓕⁻ (𝓕⁻ f)) ε s =
        (-1 : ℂ) ^ ε.val * localZetaRealInt f ε s := by
      have hff : ∀ x : ℝ, (𝓕⁻ (𝓕⁻ f)) x = f (-x) := fun x ↦ by
        rw [SchwartzMap.fourierInv_apply_eq_fourier_neg,
          FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ))]
      rw [localZetaRealInt, localZetaRealInt, ← integral_const_mul]
      have hchg := Measure.integral_comp_mul_left
        (g := fun y : ℝ ↦ (-1 : ℂ) ^ ε.val * realZetaIntegrand f ε s y) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hchg
      rw [← hchg]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      simp only [realZetaIntegrand, hff, abs_neg]
      have hsgn : (SignType.sign (-x) : ℂ) ^ ε.val =
          (-1 : ℂ) ^ ε.val * (SignType.sign x : ℂ) ^ ε.val := by
        rcases lt_or_gt_of_ne hx with h | h
        · rw [sign_pos_pow_zmod ε (neg_pos.mpr h), sign_neg_pow_zmod ε h, ← mul_pow]; simp
        · rw [sign_neg_pow_zmod ε (neg_lt_zero.mpr h), sign_pos_pow_zmod ε h, mul_one]
      rw [hsgn]
      have hsq : (-1 : ℂ) ^ ε.val * (-1 : ℂ) ^ ε.val = 1 := by rw [← mul_pow]; simp
      calc
        f (-x) * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)
          = ((-1 : ℂ) ^ ε.val * (-1 : ℂ) ^ ε.val) *
              (f (-x) * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)) := by
              rw [hsq, one_mul]
        _ = (-1 : ℂ) ^ ε.val * (f (-x) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
              ((-1 : ℂ) ^ ε.val * (SignType.sign x : ℂ) ^ ε.val))) := by ring
    rw [hinv, localZetaReal_eq_int_of_re_pos f ε hs0]
    have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases hε ε with rfl | rfl
    · simp only [↓reduceIte] at h1 h2
      rw [rhoReal_zero, rhoReal_zero, ZMod.val_zero, pow_zero, one_mul, ← mul_assoc,
        rhoRealEven_mul_rhoRealEven_one_sub h1 h2, one_mul]
    · simp only [one_ne_zero, ↓reduceIte] at h1 h2
      rw [rhoReal_one, rhoReal_one, ZMod.val_one, pow_one]
      calc
        localZetaRealInt f 1 s
          = -(rhoRealOdd s * rhoRealOdd (1 - s)) * localZetaRealInt f 1 s := by
              rw [rhoRealOdd_mul_rhoRealOdd_one_sub h1 h2]; ring
        _ = rhoRealOdd s * (rhoRealOdd (1 - s) * (-1 * localZetaRealInt f 1 s)) := by ring

/-! ### Poles and Residues of `Z_ℝ(f, ε, s)` -/

/-- Every pole of `localZetaReal f ε` is at most simple (`-1 ≤ meromorphicOrderAt`). -/
theorem neg_one_le_meromorphicOrderAt_localZetaReal (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (localZetaReal f ε) s := by
  by_cases hs : 0 < s.re
  · exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0)
      (analyticAt_localZetaReal_of_re_pos f ε hs).meromorphicOrderAt_nonneg
  · have hs1 : s.re < 1 := by linarith
    have heq : localZetaReal f ε =ᶠ[𝓝[≠] s]
        (rhoReal ε * fun z : ℂ ↦ localZetaRealInt (𝓕⁻ f) ε (1 - z)) :=
      (localZetaReal_eventuallyEq_rho_mul_int hs1 f ε).filter_mono nhdsWithin_le_nhds
    rw [meromorphicOrderAt_congr heq,
      meromorphicOrderAt_mul (meromorphic_rhoReal ε s)
        (analyticAt_localZetaRealInt_fourierInv_one_sub f ε hs1).meromorphicAt]
    have hrho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (rhoReal ε) s := by
      have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
      rcases hε ε with rfl | rfl
      · rw [show rhoReal 0 = rhoRealEven from funext rhoReal_zero]
        exact neg_one_le_meromorphicOrderAt_rhoRealEven s
      · rw [show rhoReal 1 = rhoRealOdd from funext rhoReal_one]
        exact neg_one_le_meromorphicOrderAt_rhoRealOdd s
    have hZ : (0 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ localZetaRealInt (𝓕⁻ f) ε (1 - z)) s :=
      (analyticAt_localZetaRealInt_fourierInv_one_sub f ε hs1).meromorphicOrderAt_nonneg
    calc (-1 : WithTop ℤ) = (-1 : WithTop ℤ) + 0 := by simp
      _ ≤ _ := add_le_add hrho hZ

/-- Any pole of `localZetaReal f 0` lies in `{-2k : k ∈ ℕ}`. -/
theorem eq_neg_two_mul_of_meromorphicOrderAt_localZetaReal_zero_lt_zero (f : 𝓢(ℝ, ℂ)) {s : ℂ}
    (h : meromorphicOrderAt (localZetaReal f 0) s < 0) :
    ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  have hs1 : s.re < 1 := by
    by_contra hge
    have hpos : 0 < s.re := by linarith
    exact not_le_of_gt h (analyticAt_localZetaReal_of_re_pos f 0 hpos).meromorphicOrderAt_nonneg
  have hrho0 : rhoReal 0 = rhoRealEven := funext rhoReal_zero
  have heq : localZetaReal f 0 =ᶠ[𝓝[≠] s]
      (rhoRealEven * fun z : ℂ ↦ localZetaRealInt (𝓕⁻ f) 0 (1 - z)) := by
    change localZetaReal f 0 =ᶠ[𝓝[≠] s]
      fun z : ℂ ↦ rhoRealEven z * localZetaRealInt (𝓕⁻ f) 0 (1 - z)
    simpa [hrho0] using
      (localZetaReal_eventuallyEq_rho_mul_int hs1 f 0).filter_mono (nhdsWithin_le_nhds (s := {s}ᶜ))
  rw [meromorphicOrderAt_congr heq,
    meromorphicOrderAt_mul (meromorphic_rhoRealEven s)
      (analyticAt_localZetaRealInt_fourierInv_one_sub f 0 hs1).meromorphicAt] at h
  have hZ : (0 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ localZetaRealInt (𝓕⁻ f) 0 (1 - z)) s :=
    (analyticAt_localZetaRealInt_fourierInv_one_sub f 0 hs1).meromorphicOrderAt_nonneg
  have hrho : meromorphicOrderAt rhoRealEven s < 0 := by
    by_contra hge
    have h0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt rhoRealEven s := le_of_not_gt hge
    exact not_le_of_gt h (by simpa using add_le_add h0 hZ)
  exact (meromorphicOrderAt_rhoRealEven_lt_zero_iff s).mp hrho

/-- Any pole of `localZetaReal f 1` lies in `{-(2k + 1) : k ∈ ℕ}`. -/
theorem eq_neg_two_mul_sub_one_of_meromorphicOrderAt_localZetaReal_one_lt_zero (f : 𝓢(ℝ, ℂ)) {s : ℂ}
    (h : meromorphicOrderAt (localZetaReal f 1) s < 0) :
    ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  have hs1 : s.re < 1 := by
    by_contra hge
    have hpos : 0 < s.re := by linarith
    exact not_le_of_gt h (analyticAt_localZetaReal_of_re_pos f 1 hpos).meromorphicOrderAt_nonneg
  have hrho1 : rhoReal 1 = rhoRealOdd := funext rhoReal_one
  have heq : localZetaReal f 1 =ᶠ[𝓝[≠] s]
      (rhoRealOdd * fun z : ℂ ↦ localZetaRealInt (𝓕⁻ f) 1 (1 - z)) := by
    change localZetaReal f 1 =ᶠ[𝓝[≠] s]
      fun z : ℂ ↦ rhoRealOdd z * localZetaRealInt (𝓕⁻ f) 1 (1 - z)
    simpa [hrho1] using
      (localZetaReal_eventuallyEq_rho_mul_int hs1 f 1).filter_mono (nhdsWithin_le_nhds (s := {s}ᶜ))
  rw [meromorphicOrderAt_congr heq,
    meromorphicOrderAt_mul (meromorphic_rhoRealOdd s)
      (analyticAt_localZetaRealInt_fourierInv_one_sub f 1 hs1).meromorphicAt] at h
  have hZ : (0 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ localZetaRealInt (𝓕⁻ f) 1 (1 - z)) s :=
    (analyticAt_localZetaRealInt_fourierInv_one_sub f 1 hs1).meromorphicOrderAt_nonneg
  have hrho : meromorphicOrderAt rhoRealOdd s < 0 := by
    by_contra hge
    have h0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt rhoRealOdd s := le_of_not_gt hge
    exact not_le_of_gt h (by simpa using add_le_add h0 hZ)
  exact (meromorphicOrderAt_rhoRealOdd_lt_zero_iff s).mp hrho

/-- Residue of `localZetaReal f 0` at `s = -2k` expressed via `residue rhoRealEven` and
`localZetaRealInt (𝓕⁻ f) 0 (1 + 2k)`. -/
theorem residue_localZetaReal_zero_eq_mul (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    residue (localZetaReal f 0) (-((2 * k : ℕ) : ℂ)) =
      residue rhoRealEven (-((2 * k : ℕ) : ℂ)) *
        localZetaRealInt (𝓕⁻ f) 0 (1 + ((2 * k : ℕ) : ℂ)) := by
  set s₀ : ℂ := -((2 * k : ℕ) : ℂ)
  have hs1 : s₀.re < 1 := by
    simp only [s₀, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have hrho0 : rhoReal 0 = rhoRealEven := funext rhoReal_zero
  have heq : localZetaReal f 0 =ᶠ[𝓝[≠] s₀]
      fun z : ℂ ↦ rhoRealEven z * localZetaRealInt (𝓕⁻ f) 0 (1 - z) := by
    simpa [hrho0] using
      (localZetaReal_eventuallyEq_rho_mul_int hs1 f 0).filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  rw [residue_congr_nhdsNE heq,
    residue_mul_analyticAt (meromorphic_rhoRealEven s₀)
      (neg_one_le_meromorphicOrderAt_rhoRealEven s₀)
      (analyticAt_localZetaRealInt_fourierInv_one_sub f 0 hs1)]
  simp only [s₀, sub_neg_eq_add]

/-- Residue of `localZetaReal f 1` at `s = -(2k + 1)` expressed via `residue rhoRealOdd` and
`localZetaRealInt (𝓕⁻ f) 1 (1 + (2k + 1))`. -/
theorem residue_localZetaReal_one_eq_mul (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    residue (localZetaReal f 1) (-((2 * k + 1 : ℕ) : ℂ)) =
      residue rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) *
        localZetaRealInt (𝓕⁻ f) 1 (1 + ((2 * k + 1 : ℕ) : ℂ)) := by
  set s₀ : ℂ := -((2 * k + 1 : ℕ) : ℂ)
  have hs1 : s₀.re < 1 := by
    simp only [s₀, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
  have hrho1 : rhoReal 1 = rhoRealOdd := funext rhoReal_one
  have heq : localZetaReal f 1 =ᶠ[𝓝[≠] s₀]
      fun z : ℂ ↦ rhoRealOdd z * localZetaRealInt (𝓕⁻ f) 1 (1 - z) := by
    simpa [hrho1] using
      (localZetaReal_eventuallyEq_rho_mul_int hs1 f 1).filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  rw [residue_congr_nhdsNE heq,
    residue_mul_analyticAt (meromorphic_rhoRealOdd s₀)
      (neg_one_le_meromorphicOrderAt_rhoRealOdd s₀)
      (analyticAt_localZetaRealInt_fourierInv_one_sub f 1 hs1)]
  simp only [s₀, sub_neg_eq_add]

/-- Helper: `((∂_{(1 : ℝ)})^[n] f) x = iteratedDeriv n f x`. -/
private lemma iterate_lineDerivOp_one_apply (f : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    ((∂_{(1 : ℝ)})^[n] f) x = iteratedDeriv n f x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (∂_{(1 : ℝ)} f), iteratedDeriv_succ']
    have hfun : ((∂_{(1 : ℝ)} f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv (f : ℝ → ℂ) := by
      ext y
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    rw [hfun]

/-- Fourier-moment identity on `ℝ`:
`(-(2πi))^n * ∫ y : ℝ, (𝓕⁻ f) y * y^n dy = iteratedDeriv n f 0`. -/
theorem fourierInv_moment_real (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    (-(2 * (Real.pi : ℂ) * I)) ^ n * ∫ y : ℝ, (𝓕⁻ f) y * (y : ℂ) ^ n =
      iteratedDeriv n f 0 := by
  have hinv : ∫ y : ℝ, (𝓕⁻ ((∂_{(1 : ℝ)})^[n] f)) y = ((∂_{(1 : ℝ)})^[n] f) 0 := by
    have hF := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ 0)
      (FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ))
        ((∂_{(1 : ℝ)})^[n] f))
    rw [← hF, SchwartzMap.fourier_coe, Real.fourier_eq]
    simp
  rw [← iterate_lineDerivOp_one_apply, ← hinv, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [SchwartzMap.fourierInv_iterate_lineDerivOp_apply]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, mul_pow]
  ring

/-- Evaluation of `localZetaRealInt (𝓕⁻ f) 0 (1 + 2k)` as the `2k`-th Fourier moment. -/
theorem localZetaRealInt_fourierInv_zero_one_add_two_mul (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    localZetaRealInt (𝓕⁻ f) 0 (1 + ((2 * k : ℕ) : ℂ)) =
      ∫ y : ℝ, (𝓕⁻ f) y * (y : ℂ) ^ (2 * k) := by
  rw [localZetaRealInt_def]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with y _
  simp only [ZMod.val_zero, pow_zero, mul_one, add_sub_cancel_left, Complex.cpow_natCast]
  have heven : ((|y| : ℝ) : ℂ) ^ (2 * k) = (y : ℂ) ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← ofReal_pow, sq_abs]
    simp
  rw [heven]

/-- Evaluation of `localZetaRealInt (𝓕⁻ f) 1 (1 + (2k + 1))` as the `(2k + 1)`-th Fourier moment. -/
theorem localZetaRealInt_fourierInv_one_one_add_two_mul_add_one (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    localZetaRealInt (𝓕⁻ f) 1 (1 + ((2 * k + 1 : ℕ) : ℂ)) =
      ∫ y : ℝ, (𝓕⁻ f) y * (y : ℂ) ^ (2 * k + 1) := by
  rw [localZetaRealInt_def]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with y hy
  simp only [ZMod.val_one, pow_one, add_sub_cancel_left, Complex.cpow_natCast]
  have hodd : ((|y| : ℝ) : ℂ) ^ (2 * k + 1) * (SignType.sign y : ℂ) = (y : ℂ) ^ (2 * k + 1) := by
    have heven : ((|y| : ℝ) : ℂ) ^ (2 * k) = (y : ℂ) ^ (2 * k) := by
      rw [pow_mul, pow_mul, ← ofReal_pow, sq_abs]
      simp
    have h1 : ((|y| : ℝ) : ℂ) * (SignType.sign y : ℂ) = (y : ℂ) := by
      rcases lt_or_gt_of_ne hy with h | h <;> simp [h, abs_of_neg, abs_of_pos]
    rw [pow_succ, heven, mul_assoc, h1, pow_succ]
  rw [hodd]

/-- **Derivative residue formula at real places (even case)**:
`Res_{s = -2k} Z_ℝ(f, 0, s) = (2 / (2k)!) * f^{(2k)}(0)`. -/
theorem residue_localZetaReal_zero_eq_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    residue (localZetaReal f 0) (-((2 * k : ℕ) : ℂ)) =
      (2 / ((2 * k).factorial : ℂ)) * iteratedDeriv (2 * k) f 0 := by
  rw [residue_localZetaReal_zero_eq_mul, residue_rhoRealEven_eq_fourier_factor,
    localZetaRealInt_fourierInv_zero_one_add_two_mul, mul_assoc, fourierInv_moment_real]

/-- **Derivative residue formula at real places (odd case)**:
`Res_{s = -(2k + 1)} Z_ℝ(f, 1, s) = (2 / (2k + 1)!) * f^{(2k + 1)}(0)`. -/
theorem residue_localZetaReal_one_eq_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    residue (localZetaReal f 1) (-((2 * k + 1 : ℕ) : ℂ)) =
      (2 / ((2 * k + 1).factorial : ℂ)) * iteratedDeriv (2 * k + 1) f 0 := by
  rw [residue_localZetaReal_one_eq_mul, residue_rhoRealOdd_eq_fourier_factor,
    localZetaRealInt_fourierInv_one_one_add_two_mul_add_one, mul_assoc, fourierInv_moment_real]

/-- Helper: `iteratedDeriv i (fun x : ℝ ↦ (x : ℂ) ^ n) x = (n.descFactorial i : ℂ) * x^(n - i)`. -/
private lemma iteratedDeriv_ofReal_pow (i n : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t : ℝ ↦ (t : ℂ) ^ n) x =
      (n.descFactorial i : ℂ) * (x : ℂ) ^ (n - i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv i (fun t : ℝ ↦ (t : ℂ) ^ n) =
        fun t : ℝ ↦ (n.descFactorial i : ℂ) * (t : ℂ) ^ (n - i) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ (n.descFactorial i : ℂ) * (t : ℂ) ^ (n - i))
        ((n.descFactorial i : ℂ) * (((n - i : ℕ) : ℂ) * (x : ℂ) ^ (n - i - 1) * 1)) x :=
      ((Complex.ofRealCLM.hasDerivAt).pow (n - i)).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul, show n - (i + 1) = n - i - 1 by omega]
    ring

/-- Helper: `iteratedDeriv n (fun x ↦ x^n * g(x)) 0 = n! * g(0)` for any smooth `g : ℝ → ℂ`. -/
private lemma iteratedDeriv_pow_mul_zero (n : ℕ) (g : 𝓢(ℝ, ℂ)) :
    iteratedDeriv n (fun x : ℝ ↦ (x : ℂ) ^ n * g x) 0 = (n.factorial : ℂ) * g 0 := by
  have h1 : ContDiff ℝ n (fun x : ℝ ↦ (x : ℂ) ^ n) :=
    (Complex.ofRealCLM.contDiff.pow n).of_le (mod_cast le_top)
  have h2 : ContDiff ℝ n (g : ℝ → ℂ) := (g.smooth ⊤).of_le (mod_cast le_top)
  change iteratedDeriv n ((fun x : ℝ ↦ (x : ℂ) ^ n) * (g : ℝ → ℂ)) 0 = _
  rw [iteratedDeriv_mul h1.contDiffAt h2.contDiffAt]
  have hpow : ∀ i ∈ Finset.range (n + 1),
      iteratedDeriv i (fun x : ℝ ↦ (x : ℂ) ^ n) 0 =
        if i = n then (n.factorial : ℂ) else 0 := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_ofReal_pow]
    split_ifs with h
    · subst h
      simp [Nat.descFactorial_self]
    · have hlt : i < n := lt_of_le_of_ne hle h
      have hsub : n - i ≠ 0 := by omega
      simp [zero_pow hsub]
  rw [Finset.sum_eq_single n]
  · simp [hpow n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · intro i hi hne
    simp [hpow i hi, hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- Existence of a Schwartz function on `ℝ` with nonzero residue `2` at any real pole:
`f_n(x) = x^n * exp(-π x²)` satisfies `Res_{s = -n} Z_ℝ(f_n, n mod 2, s) = 2`. -/
def realPoleWitness (n : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) gaussianRealEven

/-- `realPoleWitness (2 * k)` has residue `2` for `localZetaReal _ 0` at `s = -2k`. -/
theorem residue_localZetaReal_zero_realPoleWitness (k : ℕ) :
    residue (localZetaReal (realPoleWitness (2 * k)) 0) (-((2 * k : ℕ) : ℂ)) = 2 := by
  rw [residue_localZetaReal_zero_eq_iteratedDeriv]
  have htg : (fun x : ℝ ↦ (x : ℂ) ^ (2 * k)).HasTemperateGrowth := by fun_prop
  have hfun : (realPoleWitness (2 * k) : ℝ → ℂ) =
      fun x : ℝ ↦ (x : ℂ) ^ (2 * k) * gaussianRealEven x :=
    funext fun x ↦ by
      rw [realPoleWitness, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  rw [hfun, iteratedDeriv_pow_mul_zero, gaussianRealEven_apply]
  have hf_ne : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [hf_ne]

/-- `realPoleWitness (2 * k + 1)` has residue `2` for `localZetaReal _ 1` at `s = -(2k + 1)`. -/
theorem residue_localZetaReal_one_realPoleWitness (k : ℕ) :
    residue (localZetaReal (realPoleWitness (2 * k + 1)) 1) (-((2 * k + 1 : ℕ) : ℂ)) = 2 := by
  rw [residue_localZetaReal_one_eq_iteratedDeriv]
  have htg : (fun x : ℝ ↦ (x : ℂ) ^ (2 * k + 1)).HasTemperateGrowth := by fun_prop
  have hfun : (realPoleWitness (2 * k + 1) : ℝ → ℂ) =
      fun x : ℝ ↦ (x : ℂ) ^ (2 * k + 1) * gaussianRealEven x :=
    funext fun x ↦ by
      rw [realPoleWitness, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  rw [hfun, iteratedDeriv_pow_mul_zero, gaussianRealEven_apply]
  have hf_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [hf_ne]

/-- **Exact simple-pole locus at real places (even case)**: `s` is a pole (equivalently, simple
pole) of `Z_ℝ(f, 0, ·)` for some `f ∈ 𝓢(ℝ, ℂ)` iff `s = -2k` for some `k : ℕ`. -/
theorem exists_meromorphicOrderAt_localZetaReal_zero_eq_neg_one_iff (s : ℂ) :
    (∃ f : 𝓢(ℝ, ℂ), meromorphicOrderAt (localZetaReal f 0) s = -1) ↔
      ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  constructor
  · rintro ⟨f, hf⟩
    exact eq_neg_two_mul_of_meromorphicOrderAt_localZetaReal_zero_lt_zero f (by rw [hf]; decide)
  · rintro ⟨k, rfl⟩
    refine ⟨realPoleWitness (2 * k), ?_⟩
    have hge := neg_one_le_meromorphicOrderAt_localZetaReal (realPoleWitness (2 * k)) 0
      (-((2 * k : ℕ) : ℂ))
    have hres : residue (localZetaReal (realPoleWitness (2 * k)) 0) (-((2 * k : ℕ) : ℂ)) ≠ 0 := by
      rw [residue_localZetaReal_zero_realPoleWitness]
      norm_num
    have hlt : meromorphicOrderAt (localZetaReal (realPoleWitness (2 * k)) 0)
        (-((2 * k : ℕ) : ℂ)) < 0 := by
      by_contra hnonneg
      exact hres (residue_eq_zero_of_meromorphicOrderAt_nonneg (le_of_not_gt hnonneg))
    rcases eq_or_ne (meromorphicOrderAt (localZetaReal (realPoleWitness (2 * k)) 0)
        (-((2 * k : ℕ) : ℂ))) ⊤ with htop | hne
    · rw [htop] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    · lift meromorphicOrderAt (localZetaReal (realPoleWitness (2 * k)) 0)
        (-((2 * k : ℕ) : ℂ)) to ℤ using hne with a ha
      rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hge
      rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe] at hlt
      change ((a : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ)
      rw [WithTop.coe_eq_coe]
      omega

/-- **Exact simple-pole locus at real places (odd case)**: `s` is a pole (equivalently, simple
pole) of `Z_ℝ(f, 1, ·)` for some `f ∈ 𝓢(ℝ, ℂ)` iff `s = -(2k + 1)` for some `k : ℕ`. -/
theorem exists_meromorphicOrderAt_localZetaReal_one_eq_neg_one_iff (s : ℂ) :
    (∃ f : 𝓢(ℝ, ℂ), meromorphicOrderAt (localZetaReal f 1) s = -1) ↔
      ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  constructor
  · rintro ⟨f, hf⟩
    exact eq_neg_two_mul_sub_one_of_meromorphicOrderAt_localZetaReal_one_lt_zero f
      (by rw [hf]; decide)
  · rintro ⟨k, rfl⟩
    refine ⟨realPoleWitness (2 * k + 1), ?_⟩
    have hge := neg_one_le_meromorphicOrderAt_localZetaReal (realPoleWitness (2 * k + 1)) 1
      (-((2 * k + 1 : ℕ) : ℂ))
    have hres : residue (localZetaReal (realPoleWitness (2 * k + 1)) 1)
        (-((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [residue_localZetaReal_one_realPoleWitness]
      norm_num
    have hlt : meromorphicOrderAt (localZetaReal (realPoleWitness (2 * k + 1)) 1)
        (-((2 * k + 1 : ℕ) : ℂ)) < 0 := by
      by_contra hnonneg
      exact hres (residue_eq_zero_of_meromorphicOrderAt_nonneg (le_of_not_gt hnonneg))
    rcases eq_or_ne (meromorphicOrderAt (localZetaReal (realPoleWitness (2 * k + 1)) 1)
        (-((2 * k + 1 : ℕ) : ℂ))) ⊤ with htop | hne
    · rw [htop] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    · lift meromorphicOrderAt (localZetaReal (realPoleWitness (2 * k + 1)) 1)
        (-((2 * k + 1 : ℕ) : ℂ)) to ℤ using hne with a ha
      rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hge
      rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe] at hlt
      change ((a : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ)
      rw [WithTop.coe_eq_coe]
      omega

/-! ### Tempered-Distribution Realizations of `Z_ℝ(·, ε, s)` and its Residues -/

/-- For every `s : ℂ`, `f ↦ localZetaReal f ε s` defines a continuous linear functional on
`𝓢(ℝ, ℂ)` (and hence a tempered distribution): on `0 < s.re` via `localZetaRealIntCLM`, and on
`s.re ≤ 0` via `rhoReal ε s • (localZetaRealIntCLM ε _ ∘L fourierInvCLM)`. -/
def localZetaRealCLM (ε : ZMod 2) (s : ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  if hs : 0 < s.re then
    localZetaRealIntCLM ε hs
  else
    rhoReal ε s • ((localZetaRealIntCLM ε (s := 1 - s) (by simp; linarith)).comp
      (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)))

/-- Evaluating `localZetaRealCLM ε s` at `f` gives `localZetaReal f ε s`. -/
@[simp]
theorem localZetaRealCLM_apply (ε : ZMod 2) (s : ℂ) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealCLM ε s f = localZetaReal f ε s := by
  unfold localZetaRealCLM localZetaReal
  split_ifs with hs
  · rfl
  · rfl

/-- The tempered distribution `Z_ℝ(·, ε, s) ∈ 𝓢'(ℝ, ℂ)` for every `ε : ZMod 2` and `s : ℂ`. -/
def localZetaRealDist (ε : ZMod 2) (s : ℂ) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaRealCLM ε s)

/-- Evaluating `localZetaRealDist ε s` at `f` gives `localZetaReal f ε s`. -/
@[simp]
theorem localZetaRealDist_apply (ε : ZMod 2) (s : ℂ) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealDist ε s f = localZetaReal f ε s :=
  localZetaRealCLM_apply ε s f

/-- Continuous linear functional `f ↦ Res_{s = -2k} Z_ℝ(f, 0, s)` in `StrongDual ℂ 𝓢(ℝ, ℂ)`. -/
def localZetaRealZeroResidueCLM (k : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  residue rhoRealEven (-((2 * k : ℕ) : ℂ)) •
    ((localZetaRealIntCLM 0 (s := 1 + ((2 * k : ℕ) : ℂ))
      (by simp only [add_re, one_re, natCast_re]; positivity)).comp
      (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)))

/-- Unfolding formula for `localZetaRealZeroResidueCLM`. -/
theorem localZetaRealZeroResidueCLM_def (k : ℕ) :
    localZetaRealZeroResidueCLM k =
      residue rhoRealEven (-((2 * k : ℕ) : ℂ)) •
        ((localZetaRealIntCLM 0 (s := 1 + ((2 * k : ℕ) : ℂ))
          (by simp only [add_re, one_re, natCast_re]; positivity)).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) := by
  ext f
  rfl

/-- Evaluating `localZetaRealZeroResidueCLM k` at `f` gives
`Res_{s = -2k} Z_ℝ(f, 0, s)`. -/
@[simp]
theorem localZetaRealZeroResidueCLM_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealZeroResidueCLM k f =
      residue (localZetaReal f 0) (-((2 * k : ℕ) : ℂ)) := by
  rw [localZetaRealZeroResidueCLM_def, smul_apply,
    ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
    localZetaRealIntCLM_apply, smul_eq_mul, residue_localZetaReal_zero_eq_mul]

/-- The residue tempered distribution `f ↦ Res_{s = -2k} Z_ℝ(f, 0, s)` in `𝓢'(ℝ, ℂ)`. -/
def localZetaRealZeroResidueDist (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaRealZeroResidueCLM k)

/-- Evaluating `localZetaRealZeroResidueDist k` at `f` gives
`Res_{s = -2k} Z_ℝ(f, 0, s) = (2 / (2k)!) * f^{(2k)}(0)`. -/
@[simp]
theorem localZetaRealZeroResidueDist_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealZeroResidueDist k f =
      residue (localZetaReal f 0) (-((2 * k : ℕ) : ℂ)) :=
  localZetaRealZeroResidueCLM_apply k f

/-- Continuous linear functional `f ↦ Res_{s = -(2k + 1)} Z_ℝ(f, 1, s)` in
`StrongDual ℂ 𝓢(ℝ, ℂ)`. -/
def localZetaRealOneResidueCLM (k : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  residue rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) •
    ((localZetaRealIntCLM 1 (s := 1 + ((2 * k + 1 : ℕ) : ℂ))
      (by simp only [add_re, one_re, natCast_re]; positivity)).comp
      (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)))

/-- Unfolding formula for `localZetaRealOneResidueCLM`. -/
theorem localZetaRealOneResidueCLM_def (k : ℕ) :
    localZetaRealOneResidueCLM k =
      residue rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) •
        ((localZetaRealIntCLM 1 (s := 1 + ((2 * k + 1 : ℕ) : ℂ))
          (by simp only [add_re, one_re, natCast_re]; positivity)).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) := by
  ext f
  rfl

/-- Evaluating `localZetaRealOneResidueCLM k` at `f` gives
`Res_{s = -(2k + 1)} Z_ℝ(f, 1, s)`. -/
@[simp]
theorem localZetaRealOneResidueCLM_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealOneResidueCLM k f =
      residue (localZetaReal f 1) (-((2 * k + 1 : ℕ) : ℂ)) := by
  rw [localZetaRealOneResidueCLM_def, smul_apply,
    ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
    localZetaRealIntCLM_apply, smul_eq_mul, residue_localZetaReal_one_eq_mul]

/-- The residue tempered distribution `f ↦ Res_{s = -(2k + 1)} Z_ℝ(f, 1, s)` in `𝓢'(ℝ, ℂ)`. -/
def localZetaRealOneResidueDist (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaRealOneResidueCLM k)

/-- Evaluating `localZetaRealOneResidueDist k` at `f` gives
`Res_{s = -(2k + 1)} Z_ℝ(f, 1, s) = (2 / (2k + 1)!) * f^{(2k + 1)}(0)`. -/
@[simp]
theorem localZetaRealOneResidueDist_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealOneResidueDist k f =
      residue (localZetaReal f 1) (-((2 * k + 1 : ℕ) : ℂ)) :=
  localZetaRealOneResidueCLM_apply k f

end NumberField.IdelicZeta
