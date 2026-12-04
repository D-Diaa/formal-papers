/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.NeumannSchrodinger.Transfer
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-Dimensional Interval and Half-Line Bridges for `neumannSchrodingerOp`

Bridges the abstract variational Kato–Rellich operator `TauCeti.PDE.neumannSchrodingerOp` on
one-dimensional open intervals `(a, b)` ($a < b$) and half-lines `(a, \infty)` (in particular
`(0, \infty)`) with classical one-dimensional boundary value problems:

1. **Bounded-interval forward bridge (`(a, b)`)**: any complex-valued function $u \in C([a, b])
   \cap C^2((a, b))$ with $u' \in C([a, b])$, $u'(a) = u'(b) = 0$, and $u'' \in L^2(a, b)$ embeds
   into $\mathrm{dom}(A_q)$ with $A_q u = -u'' + q u$ almost everywhere, and solves
   $R_q(\lambda) g = u$ whenever $-u'' + (q + \lambda) u = g$.
2. **Bounded-interval converse $H^2$ regularity & Neumann trace**: every $u \in \mathrm{dom}(A_q)$
   on `(a, b)` has $u' \in W^{1,2}(a, b; \mathbb{C})$ with weak derivative $q u - A_q u$ and
   vanishing endpoint traces $u'(a) = u'(b) = 0$. In particular, if $u'$ admits a continuous
   representative $w$ on $[a, b]$, then $w(a) = w(b) = 0$.
3. **Half-line forward bridge (`(a, \infty)`)**: any $u$ on $(a, \infty)$ with
   $u' \in C([a, \infty))$, $u'(a) = 0$, and $u, u', u'' \in L^2(a, \infty)$ embeds into
   $\mathrm{dom}(A_q)$ with $A_q u = -u'' + q u$, automatically satisfying the infinity boundary
   decay $u'(b) v(b) \to 0$.
4. **Domain-authentic benchmarks on `(0, 1)`**: the cosine Neumann eigenmode $\cos(\pi x)$
   ($- \Delta_N \cos(\pi x) = \pi^2 \cos(\pi x)$), constant potential resolvent
   $(-\Delta_N + 1 + 1)^{-1} 1 = \tfrac{1}{2}$, and a negative boundary sharpness counterexample
   showing $x \notin \mathrm{dom}(-\Delta_N)$ on $(0, 1)$.

## Main declarations

- `TauCeti.PDE.exists_complexW12_of_hasDerivAt`: lifts classically differentiable functions on any
  open `Ω : Opens ℝ` with `u, u' ∈ L²(Ω)` into `ComplexW12 volume Ω`.
- `TauCeti.PDE.mem_neumannSchrodingerOp_domain_of_Ioo`,
  `TauCeti.PDE.neumannSchrodingerOp_apply_ae_of_Ioo`,
  `TauCeti.PDE.neumannSchrodingerResolvent_eq_ae_of_Ioo`: bounded-interval forward bridge.
- `TauCeti.PDE.exists_w12_grad_of_mem_neumannSchrodingerOp_domain_Ioo`,
  `TauCeti.PDE.continuousOn_grad_endpoints_eq_zero_of_mem_neumannSchrodingerOp_domain`:
  bounded-interval converse $H^2$ regularity and vanishing Neumann boundary traces.
- `TauCeti.PDE.mem_neumannSchrodingerOp_domain_of_Ioi`,
  `TauCeti.PDE.neumannSchrodingerOp_apply_ae_of_Ioi`,
  `TauCeti.PDE.neumannSchrodingerResolvent_eq_ae_of_Ioi`: half-line `(a, \infty)` forward bridge.
- `TauCeti.PDE.cos_pi_mem_neumannLaplacian_domain_Ioo_zero_one`,
  `TauCeti.PDE.const_sol_resolvent_Ioo_zero_one`,
  `TauCeti.PDE.linear_notMem_neumannLaplacian_domain_Ioo_zero_one`: concrete positive and
  boundary-sharpness witnesses on `(0, 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal Gradient InnerProductSpace LinearPMap
open scoped Topology

namespace TauCeti.PDE

open MagneticSchrodinger

section General1DLift

private lemma hasWeakFDerivOn_of_lineDeriv_one {Ω : Opens ℝ} {u u' : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume Ω u u' 1) :
    HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (u' x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hs := h.smul_direction v
  rw [smul_eq_mul, mul_one] at hs
  refine hs.congr_ae_deriv (EventuallyEq.of_eq ?_)
  funext x
  simp [innerSL_apply_apply]

private lemma exists_w12_of_hasDerivAt (Ω : Opens ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ (Ω : Set ℝ), HasDerivAt f (f' t) t)
    (hf_lp : MemLp f 2 (volume.restrict Ω)) (hf'_lp : MemLp f' 2 (volume.restrict Ω)) :
    ∃ U : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value U =ᵐ[volume.restrict Ω] f ∧
        TauCeti.W1p.gradient U =ᵐ[volume.restrict Ω] f' := by
  have hloc_f : LocallyIntegrableOn f Ω volume :=
    (Lp.locallyIntegrableOn (hf_lp.toLp f) (by norm_num)).congr hf_lp.coeFn_toLp
  have hloc_f' : LocallyIntegrableOn f' Ω volume :=
    (Lp.locallyIntegrableOn (hf'_lp.toLp f') (by norm_num)).congr hf'_lp.coeFn_toLp
  have hw : HasWeakLineDerivOn volume Ω f f' 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc_f hloc_f' fun t ht ↦ by
      simpa using (hf t ht).hasFDerivAt.hasLineDerivAt 1
  have hD_lp : MemLp (fun x ↦ innerSL ℝ (f' x)) 2 (volume.restrict Ω) :=
    hf'_lp.of_le ((innerSL ℝ (E := ℝ)).continuous.comp_aestronglyMeasurable
      hf'_lp.aestronglyMeasurable) (ae_of_all _ fun t ↦ by simp)
  obtain ⟨U, hUv, hUg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hf_lp hD_lp (hasWeakFDerivOn_of_lineDeriv_one hw)
  refine ⟨U, hUv, hUg.trans (ae_of_all _ fun t ↦ ?_)⟩
  exact (InnerProductSpace.toDual ℝ ℝ).injective <| ContinuousLinearMap.ext fun z ↦ by
    simp [InnerProductSpace.toDual_apply_apply]

private lemma memLp_real_of_complex {μ : Measure ℝ} {u : ℝ → ℂ} (hu : MemLp u 2 μ) :
    MemLp (fun t ↦ (u t).re) 2 μ ∧ MemLp (fun t ↦ (u t).im) 2 μ :=
  ⟨hu.of_le (Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm (u t)),
   hu.of_le (Complex.continuous_im.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm (u t))⟩

/-- Lift a classically differentiable function `u : ℝ → ℂ` on any open set `Ω : Opens ℝ`,
with `u, du ∈ L²(Ω; ℂ)`, to an element of `ComplexW12 volume Ω`. -/
theorem exists_complexW12_of_hasDerivAt (Ω : Opens ℝ) {u du : ℝ → ℂ}
    (hu : ∀ t ∈ (Ω : Set ℝ), HasDerivAt u (du t) t)
    (hu_lp : MemLp u 2 (volume.restrict Ω)) (hdu_lp : MemLp du 2 (volume.restrict Ω)) :
    ∃ U : ComplexW12 volume Ω,
      ComplexW12.toLp U =ᵐ[volume.restrict Ω] u ∧
        ComplexW12.reGrad U =ᵐ[volume.restrict Ω] (fun t ↦ (du t).re) ∧
        ComplexW12.imGrad U =ᵐ[volume.restrict Ω] (fun t ↦ (du t).im) := by
  have hu_re : ∀ t ∈ (Ω : Set ℝ), HasDerivAt (fun s ↦ (u s).re) (du t).re t := fun t ht ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have hu_im : ∀ t ∈ (Ω : Set ℝ), HasDerivAt (fun s ↦ (u s).im) (du t).im t := fun t ht ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have ⟨hlpu_re, hlpu_im⟩ := memLp_real_of_complex hu_lp
  have ⟨hlpdu_re, hlpdu_im⟩ := memLp_real_of_complex hdu_lp
  obtain ⟨Ure, hUre_v, hUre_g⟩ := exists_w12_of_hasDerivAt Ω hu_re hlpu_re hlpdu_re
  obtain ⟨Uim, hUim_v, hUim_g⟩ := exists_w12_of_hasDerivAt Ω hu_im hlpu_im hlpdu_im
  let U : ComplexW12 volume Ω := ComplexW12.ofPair Ure Uim
  refine ⟨U, ?_, ?_, ?_⟩
  · filter_upwards [ComplexW12.toLp_apply_ae U, hUre_v, hUim_v] with t hU hre him
    rw [hU]
    simp only [U, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofPair,
      ComplexW12.im_ofPair]
    rw [hre, him, mul_comm Complex.I]
    exact Complex.re_add_im (u t)
  · simpa [U, ComplexW12.reGrad_apply] using hUre_g
  · simpa [U, ComplexW12.imGrad_apply] using hUim_g

private lemma memLp_continuousOn_Ioo {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) :
    MemLp u 2 (volume.restrict (Ioo a b)) :=
  hu.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma setIntegral_Ioo_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Ioo a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma complex_inner_L2_eq_Ioo {a b : ℝ} (hab : a ≤ b)
    (v f : Lp ℂ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))) :
    ⟪v, f⟫_ℂ = ∫ t in a..b, conj (v t) * f t := by
  rw [L2.inner_def]
  have heq : ∫ t in (Ioo a b), ⟪v t, f t⟫_ℂ = ∫ t in Ioo a b, conj (v t) * f t :=
    integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm])
  simpa [setIntegral_Ioo_eq_intervalIntegral hab] using heq

private lemma real_inner_L2_eq_Ioo {a b : ℝ} (hab : a ≤ b)
    (v f : Lp ℝ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))) :
    ⟪v, f⟫_ℝ = ∫ t in a..b, v t * f t := by
  rw [L2.inner_def]
  have heq : ∫ t in (Ioo a b), ⟪v t, f t⟫_ℝ = ∫ t in Ioo a b, v t * f t :=
    integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm])
  simpa [setIntegral_Ioo_eq_intervalIntegral hab] using heq

private lemma eq_zero_of_forall_toLp_inner_eq_zero_1d {Ω : Opens ℝ}
    {f : Lp ℂ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ))}
    (hf : ∀ v : ComplexW12 (volume : Measure ℝ) Ω, ⟪ComplexW12.toLp v, f⟫_ℂ = 0) : f = 0 :=
  inner_self_eq_zero.mp <| Set.mem_singleton_iff.mp <| closure_minimal
    (by rintro _ ⟨v, rfl⟩; exact hf v)
    (isClosed_singleton.preimage (continuous_id.inner continuous_const))
    (ComplexW12.denseRange_toLp f)

end General1DLift

section BoundedIntervalForward

private lemma integral_Ioo_grad_mul_deriv_of_zero_endpoints {a b : ℝ} (hab : a < b)
    (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {d d' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Icc a b)) (hd_deriv : ∀ t ∈ Ioo a b, HasDerivAt d (d' t) t)
    (hd_a : d a = 0) (hd_b : d b = 0) (hd'_lp : MemLp d' 2 (volume.restrict (Ioo a b))) :
    ∫ t in Ioo a b, TauCeti.W1p.gradient v t * d t =
      -∫ t in Ioo a b, TauCeti.W1p.value v t * d' t := by
  obtain ⟨D, hDv, hDg⟩ := exists_w12_of_hasDerivAt ⟨Ioo a b, isOpen_Ioo⟩ hd_deriv
    (memLp_continuousOn_Ioo hd_cont) hd'_lp
  let dMap : C(Icc a b, ℝ) := ⟨d ∘ Subtype.val, hd_cont.domRestrict⟩
  have hdMap (t : Icc a b) : dMap t = d t.1 := rfl
  have hrepD : TauCeti.W1p.intervalRepresentativeL hab D = dMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab D dMap).2
    filter_upwards [hDv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [hdMap, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have htrD : TauCeti.W1p.intervalTraceL hab D = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrepD]
    exact Prod.ext (hdMap _ ▸ hd_a) (hdMap _ ▸ hd_b)
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab D v
  rw [htrD] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self, zero_sub] at hibp
  have hL : ∫ t in Ioo a b, TauCeti.W1p.gradient v t * d t =
      ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL hab D (projIcc a b hab.le t) *
        TauCeti.W1p.gradient v t := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    rw [hrepD, hdMap, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem), mul_comm]
  have hR : ∫ t in Ioo a b, TauCeti.W1p.value v t * d' t =
      ∫ t in a..b, TauCeti.W1p.gradient D t *
        TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hDg, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v] with t hg hv
    rw [hg, hv, mul_comm]
  rw [hL, hR]
  exact hibp

private lemma complexGradientForm_eq_neg_ddu_inner {a b : ℝ} (hab : a < b) {du ddu : ℝ → ℂ}
    (hdu_cont : ContinuousOn du (Icc a b)) (hddu_deriv : ∀ t ∈ Ioo a b, HasDerivAt du (ddu t) t)
    (ha0 : du a = 0) (hb0 : du b = 0) (hddu_lp : MemLp ddu 2 (volume.restrict (Ioo a b)))
    {U : ComplexW12 volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hUre : ComplexW12.reGrad U =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (du t).re)
    (hUim : ComplexW12.imGrad U =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (du t).im)
    (v : ComplexW12 volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ComplexW12.complexGradientForm volume ⟨Ioo a b, isOpen_Ioo⟩ v U =
      ⟪ComplexW12.toLp v, (-hddu_lp.toLp ddu)⟫_ℂ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hdu_re_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (du s).re) (ddu t).re t := fun t ht ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hddu_deriv t ht)
  have hdu_im_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (du s).im) (ddu t).im t := fun t ht ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hddu_deriv t ht)
  have hddu_re_lp := (memLp_real_of_complex hddu_lp).1
  have hddu_im_lp := (memLp_real_of_complex hddu_lp).2
  have ha_re : (du a).re = 0 := by rw [ha0, Complex.zero_re]
  have hb_re : (du b).re = 0 := by rw [hb0, Complex.zero_re]
  have ha_im : (du a).im = 0 := by rw [ha0, Complex.zero_im]
  have hb_im : (du b).im = 0 := by rw [hb0, Complex.zero_im]
  have hpair (w : TauCeti.W1p volume Ω 2) {d d' : ℝ → ℝ}
      {gW : Lp ℝ 2 (volume.restrict (Ω : Set ℝ))}
      (hgW : gW =ᵐ[volume.restrict (Ioo a b)] d)
      (hdc : ContinuousOn d (Icc a b)) (hdd : ∀ t ∈ Ioo a b, HasDerivAt d (d' t) t)
      (hda : d a = 0) (hdb : d b = 0) (hd'lp : MemLp d' 2 (volume.restrict (Ioo a b))) :
      ⟪TauCeti.W1p.gradient w, gW⟫_ℝ = -∫ t in Ioo a b, TauCeti.W1p.value w t * d' t := by
    rw [real_inner_L2_eq_Ioo hab.le, ← setIntegral_Ioo_eq_intervalIntegral hab.le]
    have h1 : ∫ t in Ioo a b, TauCeti.W1p.gradient w t * gW t =
        ∫ t in Ioo a b, TauCeti.W1p.gradient w t * d t := by
      refine integral_congr_ae ?_
      filter_upwards [hgW] with t ht
      rw [ht]
    rw [h1]
    exact integral_Ioo_grad_mul_deriv_of_zero_endpoints hab w hdc hdd hda hdb hd'lp
  have hre_re := hpair v.re hUre (Complex.continuous_re.comp_continuousOn hdu_cont) hdu_re_deriv
    ha_re hb_re hddu_re_lp
  have him_im := hpair v.im hUim (Complex.continuous_im.comp_continuousOn hdu_cont) hdu_im_deriv
    ha_im hb_im hddu_im_lp
  have hre_im := hpair v.re hUim (Complex.continuous_im.comp_continuousOn hdu_cont) hdu_im_deriv
    ha_im hb_im hddu_im_lp
  have him_re := hpair v.im hUre (Complex.continuous_re.comp_continuousOn hdu_cont) hdu_re_deriv
    ha_re hb_re hddu_re_lp
  have hrhs : ⟪ComplexW12.toLp v, (-hddu_lp.toLp ddu)⟫_ℂ =
      ⟨-(∫ t in Ioo a b, TauCeti.W1p.value v.re t * (ddu t).re) +
          -(∫ t in Ioo a b, TauCeti.W1p.value v.im t * (ddu t).im),
        -(∫ t in Ioo a b, TauCeti.W1p.value v.re t * (ddu t).im) -
          -(∫ t in Ioo a b, TauCeti.W1p.value v.im t * (ddu t).re)⟩ := by
    have hvre : MemLp (fun t ↦ TauCeti.W1p.value v.re t) 2 (volume.restrict (Ioo a b)) :=
      Lp.memLp (TauCeti.W1p.value v.re)
    have hvim : MemLp (fun t ↦ TauCeti.W1p.value v.im t) 2 (volume.restrict (Ioo a b)) :=
      Lp.memLp (TauCeti.W1p.value v.im)
    have hint1 : Integrable (fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).re))
        (volume.restrict (Ioo a b)) := (hvre.integrable_mul hddu_re_lp).neg
    have hint2 : Integrable (fun t ↦ -(TauCeti.W1p.value v.im t * (ddu t).im))
        (volume.restrict (Ioo a b)) := (hvim.integrable_mul hddu_im_lp).neg
    have hint3 : Integrable (fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).im))
        (volume.restrict (Ioo a b)) := (hvre.integrable_mul hddu_im_lp).neg
    have hint4 : Integrable (fun t ↦ -(TauCeti.W1p.value v.im t * (ddu t).re))
        (volume.restrict (Ioo a b)) := (hvim.integrable_mul hddu_re_lp).neg
    have hf : Integrable (fun t ↦ ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ)
        (volume.restrict (Ioo a b)) :=
      L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp v) (-hddu_lp.toLp ddu)
    rw [L2.inner_def]
    change (∫ t in Ioo a b, ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ) = _
    apply Complex.ext
    · have hre_int : (∫ t in Ioo a b, ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).re =
          ∫ t in Ioo a b, (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).re := by
        simpa [RCLike.re_to_complex] using (integral_re hf).symm
      have heq : (fun t ↦ (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).re) =ᵐ[
          volume.restrict (Ioo a b)]
          fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).re) +
            -(TauCeti.W1p.value v.im t * (ddu t).im) := by
        filter_upwards [ComplexW12.toLp_apply_ae v, Lp.coeFn_neg (hddu_lp.toLp ddu),
          hddu_lp.coeFn_toLp] with t hv hn hd
        rw [hv, ComplexW12.rePart_apply, ComplexW12.imPart_apply, RCLike.inner_apply, hn,
          Pi.neg_apply, hd]
        simp [Complex.mul_re]; ring
      rw [hre_int, integral_congr_ae heq, integral_add hint1 hint2]
      simp only [MeasureTheory.integral_neg]
    · have him_int : (∫ t in Ioo a b, ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).im =
          ∫ t in Ioo a b, (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).im := by
        simpa [RCLike.im_to_complex] using (integral_im hf).symm
      have heq : (fun t ↦ (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).im) =ᵐ[
          volume.restrict (Ioo a b)]
          fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).im) -
            -(TauCeti.W1p.value v.im t * (ddu t).re) := by
        filter_upwards [ComplexW12.toLp_apply_ae v, Lp.coeFn_neg (hddu_lp.toLp ddu),
          hddu_lp.coeFn_toLp] with t hv hn hd
        rw [hv, ComplexW12.rePart_apply, ComplexW12.imPart_apply, RCLike.inner_apply, hn,
          Pi.neg_apply, hd]
        simp [Complex.mul_im]; ring
      rw [him_int, integral_congr_ae heq, integral_sub hint3 hint4]
      simp only [MeasureTheory.integral_neg]
  rw [ComplexW12.complexGradientForm_eq_grad_inner, ComplexW12.reGrad_apply,
    ComplexW12.imGrad_apply, hre_re, him_im, hre_im, him_re, ← hrhs]

/-- Forward classical-to-operator bridge on a bounded interval `(a, b)`: if `u ∈ C([a, b])` has
continuous derivative `du` on `[a, b]` vanishing at `a` and `b`, and second derivative `ddu ∈ L²`,
then every `U : Lp ℂ 2 (volume.restrict (Ioo a b))` agreeing a.e. with `u` lies in
`dom(neumannSchrodingerOp)` and satisfies `A_q U = -u'' + q u` a.e. -/
theorem mem_neumannSchrodingerOp_domain_of_Ioo {a b : ℝ} (hab : a < b)
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioo a b))) {u du ddu : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc a b)) (hdu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (du t) t)
    (hdu_cont : ContinuousOn du (Icc a b)) (ha0 : du a = 0) (hb0 : du b = 0)
    (hddu_deriv : ∀ t ∈ Ioo a b, HasDerivAt du (ddu t) t)
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioo a b)))
    {U : Lp ℂ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    (hU : U =ᵐ[volume.restrict (Ioo a b)] u) :
    U ∈ (neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq).domain := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  obtain ⟨Uw, hUw_val, hUw_re, hUw_im⟩ := exists_complexW12_of_hasDerivAt Ω hdu_deriv
    (memLp_continuousOn_Ioo hu_cont) (memLp_continuousOn_Ioo hdu_cont)
  have hUw_eq : ComplexW12.toLp Uw = U := Lp.ext (hUw_val.trans hU.symm)
  have hddu_lp' : MemLp ddu 2 (volume.restrict (Ω : Set ℝ)) := hddu_lp
  rw [mem_neumannSchrodingerOp_domain_iff]
  refine ⟨Uw, hUw_eq, -hddu_lp'.toLp ddu + complexPotentialMulL2 volume Ω q hq U, fun v ↦ ?_⟩
  rw [neumannSchrodingerForm_apply, hUw_eq, inner_add_right,
    complexGradientForm_eq_neg_ddu_inner hab hdu_cont hddu_deriv ha0 hb0 hddu_lp hUw_re hUw_im v]

/-- Operator evaluation formula on a bounded interval `(a, b)`: under the hypotheses of
`mem_neumannSchrodingerOp_domain_of_Ioo`, `A_q U =ᵐ -u'' + q u`. -/
theorem neumannSchrodingerOp_apply_ae_of_Ioo {a b : ℝ} (hab : a < b)
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioo a b))) {u du ddu : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc a b)) (hdu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (du t) t)
    (hdu_cont : ContinuousOn du (Icc a b)) (ha0 : du a = 0) (hb0 : du b = 0)
    (hddu_deriv : ∀ t ∈ Ioo a b, HasDerivAt du (ddu t) t)
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioo a b)))
    {U : Lp ℂ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    (hU : U =ᵐ[volume.restrict (Ioo a b)] u)
    (hmem : U ∈ (neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq).domain) :
    neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq ⟨U, hmem⟩ =ᵐ[
        volume.restrict (Ioo a b)]
      fun t ↦ -ddu t + (q t : ℂ) * u t := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  obtain ⟨Uw, hUw_val, hUw_re, hUw_im⟩ := exists_complexW12_of_hasDerivAt Ω hdu_deriv
    (memLp_continuousOn_Ioo hu_cont) (memLp_continuousOn_Ioo hdu_cont)
  have hUw_eq : ComplexW12.toLp Uw = U := Lp.ext (hUw_val.trans hU.symm)
  have hddu_lp' : MemLp ddu 2 (volume.restrict (Ω : Set ℝ)) := hddu_lp
  let f : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
    -hddu_lp'.toLp ddu + complexPotentialMulL2 volume Ω q hq U
  have hf_eq : neumannSchrodingerOp volume Ω q hq ⟨U, hmem⟩ = f := by
    refine sub_eq_zero.mp (eq_zero_of_forall_toLp_inner_eq_zero_1d fun v ↦ ?_)
    rw [inner_sub_right, inner_neumannSchrodingerOp_apply volume Ω q hq ⟨U, hmem⟩ hUw_eq v,
      neumannSchrodingerForm_apply, hUw_eq,
      complexGradientForm_eq_neg_ddu_inner hab hdu_cont hddu_deriv ha0 hb0 hddu_lp
        hUw_re hUw_im v,
      inner_add_right, sub_self]
  rw [hf_eq]
  filter_upwards [Lp.coeFn_add (-hddu_lp'.toLp ddu) (complexPotentialMulL2 volume Ω q hq U),
    Lp.coeFn_neg (hddu_lp'.toLp ddu), hddu_lp'.coeFn_toLp,
    complexPotentialMulL2_apply_ae volume Ω hq U, hU] with t hadd hneg hddu hmq hut
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hddu, hmq, hut]

/-- Bounded-interval resolvent identification: if `u` satisfies `-u'' + (q + λ) u = g` a.e. on
`(a, b)` with `u'(a) = u'(b) = 0`, and `-λ ∈ resolventSet(A_q)`, then `R_q(λ) G =ᵐ u`. -/
theorem neumannSchrodingerResolvent_eq_ae_of_Ioo {a b : ℝ} (hab : a < b)
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioo a b))) {u du ddu g : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc a b)) (hdu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (du t) t)
    (hdu_cont : ContinuousOn du (Icc a b)) (ha0 : du a = 0) (hb0 : du b = 0)
    (hddu_deriv : ∀ t ∈ Ioo a b, HasDerivAt du (ddu t) t)
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioo a b)))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq).resolventSet)
    (hpde : ∀ᵐ t ∂volume.restrict (Ioo a b), -ddu t + (q t : ℂ) * u t + lam * u t = g t)
    {G : Lp ℂ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    (hG : G =ᵐ[volume.restrict (Ioo a b)] g) :
    neumannSchrodingerResolvent volume ⟨Ioo a b, isOpen_Ioo⟩ q hq lam G =ᵐ[
        volume.restrict (Ioo a b)] u := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hU_lp : MemLp u 2 (volume.restrict (Ω : Set ℝ)) := memLp_continuousOn_Ioo hu_cont
  let U : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := hU_lp.toLp u
  have hU : U =ᵐ[volume.restrict (Ω : Set ℝ)] u := hU_lp.coeFn_toLp
  have hmem := mem_neumannSchrodingerOp_domain_of_Ioo hab q hq hu_cont hdu_deriv hdu_cont ha0 hb0
    hddu_deriv hddu_lp hU
  have hop := neumannSchrodingerOp_apply_ae_of_Ioo hab q hq hu_cont hdu_deriv hdu_cont ha0 hb0
    hddu_deriv hddu_lp hU hmem
  have heqG : neumannSchrodingerOp volume Ω q hq ⟨U, hmem⟩ + lam • U = G := Lp.ext <| by
    filter_upwards [Lp.coeFn_add (neumannSchrodingerOp volume Ω q hq ⟨U, hmem⟩) (lam • U),
      Lp.coeFn_smul lam U, hop, hU, hpde, hG] with t ha hs hA hu hp hg
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hA, hu, hp, hg]
  have hres := neumannSchrodingerResolvent_apply_add_smul volume Ω q hq hlam ⟨U, hmem⟩
  rw [heqG] at hres
  exact hres.symm ▸ hU

end BoundedIntervalForward

section BoundedIntervalConverse

private lemma inner_testFunction_re_eq_setIntegral {a b : ℝ}
    (f : Lp ℝ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)))
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ⟪TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ), f⟫_ℝ =
      ∫ t, (φ : ℝ → ℝ) t * f t := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have h1 : ⟪TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ), f⟫_ℝ =
      ∫ t in Ω, (φ : ℝ → ℝ) t * f t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω)
      (p := 2) φ] with t ht
    rw [RCLike.inner_apply, ht, conj_trivial, mul_comm]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (φ.tsupport_subset h)), zero_mul]

private lemma inner_testFunction_grad_eq_setIntegral {a b : ℝ}
    (w : Lp ℝ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)))
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ), w⟫_ℝ =
      ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * w t := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have h1 : ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ), w⟫_ℝ =
      ∫ t in Ω, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * w t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with t ht
    have hd := (φ.contDiff.of_le (by simp)).differentiable one_ne_zero t
    rw [RCLike.inner_apply, ht, conj_trivial, mul_comm, gradient_eq_deriv',
      hd.hasDerivAt.deriv, hd.lineDeriv_eq_fderiv, hd.hasFDerivAt.hasDerivAt.deriv]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  rw [lineDeriv_of_notMem_tsupport (fun h ↦ ht (φ.tsupport_subset h)), zero_mul]

/-- Regularity on `(a, b)`: every `u ∈ dom(neumannSchrodingerOp)` represented by `x : ComplexW12`
has its real and imaginary weak derivatives `x.reGrad` and `x.imGrad` in `W^{1,2}(a, b)`, with
weak second derivatives equal to the real and imaginary parts of `q u - A_q u`. -/
theorem exists_w12_grad_of_mem_neumannSchrodingerOp_domain_Ioo {a b : ℝ}
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioo a b)))
    (u : (neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq).domain)
    {x : ComplexW12 volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hx : ComplexW12.toLp x = (u : Lp ℂ 2 (volume.restrict (Ioo a b)))) :
    ∃ Wre Wim : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value Wre = x.reGrad ∧
      TauCeti.W1p.value Wim = x.imGrad ∧
      TauCeti.W1p.gradient Wre =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ (complexPotentialMulL2 volume ⟨Ioo a b, isOpen_Ioo⟩ q hq
            (u : Lp ℂ 2 (volume.restrict (Ioo a b))) t -
          neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq u t).re) ∧
      TauCeti.W1p.gradient Wim =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ (complexPotentialMulL2 volume ⟨Ioo a b, isOpen_Ioo⟩ q hq
            (u : Lp ℂ 2 (volume.restrict (Ioo a b))) t -
          neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq u t).im) := by
  let μ : Measure ℝ := volume
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let u₀ : Lp ℂ 2 (μ.restrict (Ω : Set ℝ)) := u.1
  let h : Lp ℂ 2 (μ.restrict (Ω : Set ℝ)) :=
    neumannSchrodingerOp μ Ω q hq u - complexPotentialMulL2 μ Ω q hq u₀
  let hre : Lp ℝ 2 (μ.restrict (Ω : Set ℝ)) := Complex.reCLM.compLpL 2 (μ.restrict (Ω : Set ℝ)) h
  let him : Lp ℝ 2 (μ.restrict (Ω : Set ℝ)) := Complex.imCLM.compLpL 2 (μ.restrict (Ω : Set ℝ)) h
  have htest : ∀ φ : 𝓓(Ω, ℝ),
      ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * x.reGrad t = -∫ t, (φ : ℝ → ℝ) t * (-hre t) ∧
      ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * x.imGrad t = -∫ t, (φ : ℝ → ℝ) t * (-him t) := by
    intro φ
    let w : TauCeti.W1p μ Ω 2 := TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ
    let v : ComplexW12 μ Ω := ComplexW12.ofRealW1p w
    have hv := inner_neumannSchrodingerOp_apply μ Ω q hq u hx v
    rw [neumannSchrodingerForm_apply, hx] at hv
    have hv_reGrad : ComplexW12.reGrad v = TauCeti.W1p.gradient w := by
      rw [ComplexW12.reGrad_apply, ComplexW12.re_ofRealW1p]
    have hv_imGrad : ComplexW12.imGrad v = 0 := by
      rw [ComplexW12.imGrad_apply, ComplexW12.im_ofRealW1p, ← TauCeti.W1p.gradientL_apply, map_zero]
    have hv_lp : ⟪ComplexW12.toLp v, neumannSchrodingerOp μ Ω q hq u⟫_ℂ -
        ⟪ComplexW12.toLp v, complexPotentialMulL2 μ Ω q hq u₀⟫_ℂ =
        ⟪ComplexW12.toLp v, h⟫_ℂ := by rw [inner_sub_right]
    have hgrad_inner : ComplexW12.complexGradientForm μ Ω v x = ⟪ComplexW12.toLp v, h⟫_ℂ := by
      rw [← hv_lp]; exact eq_sub_of_add_eq hv.symm
    have hgrad_simp : ComplexW12.complexGradientForm μ Ω v x =
        ⟨⟪TauCeti.W1p.gradient w, x.reGrad⟫_ℝ, ⟪TauCeti.W1p.gradient w, x.imGrad⟫_ℝ⟩ := by
      rw [ComplexW12.complexGradientForm_eq_grad_inner, hv_reGrad, hv_imGrad]
      simp only [inner_zero_left, add_zero, sub_zero]
    have hinner_lp : ⟪ComplexW12.toLp v, h⟫_ℂ =
        ⟨⟪TauCeti.W1p.value w, hre⟫_ℝ, ⟪TauCeti.W1p.value w, him⟫_ℝ⟩ := by
      have hf : Integrable (fun t ↦ ⟪ComplexW12.toLp v t, h t⟫_ℂ) (μ.restrict (Ω : Set ℝ)) :=
        L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp v) h
      have hvw_ae : ComplexW12.toLp v =ᵐ[μ.restrict (Ω : Set ℝ)]
          fun t ↦ (TauCeti.W1p.value w t : ℂ) := by
        filter_upwards [ComplexW12.toLp_apply_ae v,
          Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))] with t ht hz
        rw [ht]
        have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) = 0 := by
          rw [← TauCeti.W1p.valueL_apply, map_zero]
        have himw : TauCeti.W1p.value v.im t = 0 := by
          rw [ComplexW12.im_ofRealW1p, hval0]
          exact hz
        have hrew : TauCeti.W1p.value v.re t = TauCeti.W1p.value w t := by
          rw [ComplexW12.re_ofRealW1p]
        rw [ComplexW12.rePart_apply, ComplexW12.imPart_apply, himw, hrew]
        simp
      rw [L2.inner_def]
      apply Complex.ext
      · have hre_int : (∫ t in Ω, ⟪ComplexW12.toLp v t, h t⟫_ℂ).re =
            ∫ t in Ω, (⟪ComplexW12.toLp v t, h t⟫_ℂ).re := by
          simpa [RCLike.re_to_complex] using (integral_re hf).symm
        rw [hre_int, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hvw_ae, Complex.reCLM.coeFn_compLpL h] with t hvt hht
        rw [RCLike.inner_apply, RCLike.inner_apply, hvt, hht]
        simp only [Complex.conj_ofReal, Complex.reCLM_apply, RCLike.conj_to_real]
        simp [Complex.mul_re]
      · have him_int : (∫ t in Ω, ⟪ComplexW12.toLp v t, h t⟫_ℂ).im =
            ∫ t in Ω, (⟪ComplexW12.toLp v t, h t⟫_ℂ).im := by
          simpa [RCLike.im_to_complex] using (integral_im hf).symm
        rw [him_int, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hvw_ae, Complex.imCLM.coeFn_compLpL h] with t hvt hht
        rw [RCLike.inner_apply, RCLike.inner_apply, hvt, hht]
        simp only [Complex.conj_ofReal, Complex.imCLM_apply, RCLike.conj_to_real]
        simp [Complex.mul_im]
    rw [hgrad_simp, hinner_lp, Complex.mk.injEq] at hgrad_inner
    have hLre := congrArg id hgrad_inner.1
    have hLim := congrArg id hgrad_inner.2
    rw [inner_testFunction_grad_eq_setIntegral x.reGrad φ,
      inner_testFunction_re_eq_setIntegral hre φ] at hLre
    rw [inner_testFunction_grad_eq_setIntegral x.imGrad φ,
      inner_testFunction_re_eq_setIntegral him φ] at hLim
    simp only [mul_neg, MeasureTheory.integral_neg, neg_neg]
    exact ⟨hLre, hLim⟩
  have hwd_re : HasWeakFDerivOn μ Ω x.reGrad (fun t ↦ innerSL ℝ (-hre t)) :=
    hasWeakFDerivOn_of_lineDeriv_one <| TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, Lp.locallyIntegrableOn x.reGrad Fact.out,
        (Lp.locallyIntegrableOn (-hre) Fact.out).congr (Lp.coeFn_neg hre),
        fun φ ↦ by simpa [smul_eq_mul] using (htest φ).1⟩
  have hwd_im : HasWeakFDerivOn μ Ω x.imGrad (fun t ↦ innerSL ℝ (-him t)) :=
    hasWeakFDerivOn_of_lineDeriv_one <| TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, Lp.locallyIntegrableOn x.imGrad Fact.out,
        (Lp.locallyIntegrableOn (-him) Fact.out).congr (Lp.coeFn_neg him),
        fun φ ↦ by simpa [smul_eq_mul] using (htest φ).2⟩
  refine ⟨TauCeti.W1p.mk x.reGrad (-hre) ?_, TauCeti.W1p.mk x.imGrad (-him) ?_,
    TauCeti.W1p.value_mk _ _ _, TauCeti.W1p.value_mk _ _ _, ?_, ?_⟩
  · refine hwd_re.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_neg hre] with t ht
    rw [ht, Pi.neg_apply]
  · refine hwd_im.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_neg him] with t ht
    rw [ht, Pi.neg_apply]
  · rw [TauCeti.W1p.gradient_mk]
    filter_upwards [Lp.coeFn_neg hre, Complex.reCLM.coeFn_compLpL h,
      Lp.coeFn_sub (neumannSchrodingerOp μ Ω q hq u)
        (complexPotentialMulL2 μ Ω q hq u₀)] with t hn hr hs
    rw [hn, Pi.neg_apply, hr, Complex.reCLM_apply, hs, Pi.sub_apply]
    simp only [Complex.sub_re, μ, Ω, u₀]
    ring
  · rw [TauCeti.W1p.gradient_mk]
    filter_upwards [Lp.coeFn_neg him, Complex.imCLM.coeFn_compLpL h,
      Lp.coeFn_sub (neumannSchrodingerOp μ Ω q hq u)
        (complexPotentialMulL2 μ Ω q hq u₀)] with t hn hi hs
    rw [hn, Pi.neg_apply, hi, Complex.imCLM_apply, hs, Pi.sub_apply]
    simp only [Complex.sub_im, μ, Ω, u₀]
    ring

private lemma trace_eq_zero_of_test_one_and_coord {a b : ℝ} (hab : a < b)
    (W : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (h1 : ∫ t in Ioo a b, TauCeti.W1p.gradient W t = 0)
    (hc : ∫ t in Ioo a b, TauCeti.W1p.value W t =
      -∫ t in Ioo a b, t * TauCeti.W1p.gradient W t) :
    TauCeti.W1p.intervalTraceL hab W = (0, 0) := by
  let tr := TauCeti.W1p.intervalTraceL hab W
  have hdiff : tr.2 - tr.1 = 0 := by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab W
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨b, right_mem_Icc.2 hab.le⟩
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, h1] at hftc
    simpa only [tr, TauCeti.W1p.intervalTraceL_apply] using hftc.symm
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab
    (TauCeti.W1p.intervalCoord (a := a) (b := b) (p := 2)) W
  rw [TauCeti.W1p.intervalTraceL_intervalCoord hab] at hibp
  have hL : ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL hab
      (TauCeti.W1p.intervalCoord (a := a) (b := b) (p := 2)) (projIcc a b hab.le t) *
      TauCeti.W1p.gradient W t = ∫ t in Ioo a b, t * TauCeti.W1p.gradient W t := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    rw [TauCeti.W1p.intervalRepresentativeL_intervalCoord hab (projIcc a b hab.le t),
      congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem))]
  have hR : ∫ t in a..b, TauCeti.W1p.gradient
      (TauCeti.W1p.intervalCoord (a := a) (b := b) (p := 2)) t *
      TauCeti.W1p.intervalRepresentativeL hab W (projIcc a b hab.le t) =
      ∫ t in Ioo a b, TauCeti.W1p.value W t := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_intervalCoord (a := a) (b := b) (p := 2),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab W] with t hg hv
    rw [hg, hv, one_mul]
  rw [hL, hR] at hibp
  have hlin : b * tr.2 - a * tr.1 = 0 := by linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h1eq2 : tr.2 = tr.1 := sub_eq_zero.mp hdiff
  rw [h1eq2] at hlin
  have hmul : (b - a) * tr.1 = 0 := by linarith
  have ha0 : tr.1 = 0 := (mul_eq_zero.mp hmul).resolve_left hba
  have hb0 : tr.2 = 0 := by linarith
  exact Prod.ext ha0 hb0

/-- Vanishing Neumann boundary traces on `(a, b)`: for any `u ∈ dom(neumannSchrodingerOp)`,
the `W^{1,2}(a, b)` derivative components `Wre, Wim` from
`exists_w12_grad_of_mem_neumannSchrodingerOp_domain_Ioo` have vanishing traces `(0, 0)` at `a`
and `b`. -/
theorem intervalTraceL_grad_eq_zero_of_mem_neumannSchrodingerOp_domain_Ioo {a b : ℝ} (hab : a < b)
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioo a b)))
    (u : (neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq).domain)
    {x : ComplexW12 volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hx : ComplexW12.toLp x = (u : Lp ℂ 2 (volume.restrict (Ioo a b))))
    {Wre Wim : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hre_val : TauCeti.W1p.value Wre = x.reGrad) (him_val : TauCeti.W1p.value Wim = x.imGrad)
    (hre_grad : TauCeti.W1p.gradient Wre =ᵐ[volume.restrict (Ioo a b)]
      (fun t ↦ (complexPotentialMulL2 volume ⟨Ioo a b, isOpen_Ioo⟩ q hq
          (u : Lp ℂ 2 (volume.restrict (Ioo a b))) t -
        neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq u t).re))
    (him_grad : TauCeti.W1p.gradient Wim =ᵐ[volume.restrict (Ioo a b)]
      (fun t ↦ (complexPotentialMulL2 volume ⟨Ioo a b, isOpen_Ioo⟩ q hq
          (u : Lp ℂ 2 (volume.restrict (Ioo a b))) t -
        neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq u t).im)) :
    TauCeti.W1p.intervalTraceL hab Wre = (0, 0) ∧
      TauCeti.W1p.intervalTraceL hab Wim = (0, 0) := by
  let μ : Measure ℝ := volume
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (μ.restrict (Ω : Set ℝ)) := Real.isFiniteMeasure_restrict_Ioo a b
  let u₀ : Lp ℂ 2 (μ.restrict (Ω : Set ℝ)) := u.1
  let h : Lp ℂ 2 (μ.restrict (Ω : Set ℝ)) :=
    neumannSchrodingerOp μ Ω q hq u - complexPotentialMulL2 μ Ω q hq u₀
  have htest (ψ : TauCeti.W1p μ Ω 2)
      (hψg : TauCeti.W1p.gradient ψ =ᵐ[μ.restrict (Ω : Set ℝ)] fun _ ↦ 0)
      (hψv : TauCeti.W1p.value ψ =ᵐ[μ.restrict (Ω : Set ℝ)] fun _ ↦ 1) :
      ∫ t in Ioo a b, TauCeti.W1p.gradient Wre t = 0 ∧
      ∫ t in Ioo a b, TauCeti.W1p.gradient Wim t = 0 := by
    let v : ComplexW12 μ Ω := ComplexW12.ofRealW1p ψ
    have hv := inner_neumannSchrodingerOp_apply μ Ω q hq u hx v
    rw [neumannSchrodingerForm_apply, hx] at hv
    have hv_lp : ⟪ComplexW12.toLp v, neumannSchrodingerOp μ Ω q hq u⟫_ℂ -
        ⟪ComplexW12.toLp v, complexPotentialMulL2 μ Ω q hq u₀⟫_ℂ =
        ⟪ComplexW12.toLp v, h⟫_ℂ := by rw [inner_sub_right]
    have hgrad0 : ComplexW12.complexGradientForm μ Ω v x = 0 := by
      have hψg0 : TauCeti.W1p.gradient v.re = 0 := Lp.ext <| by
        rw [ComplexW12.re_ofRealW1p ψ]
        filter_upwards [hψg, Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))] with t ht hz
        rw [ht, hz]
        rfl
      have hv_re0 : ComplexW12.reGrad v = 0 := by
        rw [ComplexW12.reGrad_apply, hψg0]
      have hv_im0 : ComplexW12.imGrad v = 0 := by
        rw [ComplexW12.imGrad_apply, ComplexW12.im_ofRealW1p, ← TauCeti.W1p.gradientL_apply,
          map_zero]
      rw [ComplexW12.complexGradientForm_eq_grad_inner, hv_re0, hv_im0]
      simp only [inner_zero_left, add_zero, sub_zero]
      exact Complex.ext rfl rfl
    have hinner0 : ⟪ComplexW12.toLp v, h⟫_ℂ = 0 := by
      rw [← hv_lp, ← eq_sub_of_add_eq hv.symm, hgrad0]
    have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    have hinner1 (z : ℂ) : ⟪(1 : ℂ), z⟫_ℂ = z := by simp [RCLike.inner_apply]
    have hre0 : ∫ t in Ioo a b, TauCeti.W1p.gradient Wre t =
        -(⟪ComplexW12.toLp v, h⟫_ℂ).re := by
      have hf : Integrable (fun t ↦ ⟪ComplexW12.toLp v t, h t⟫_ℂ) (μ.restrict (Ω : Set ℝ)) :=
        L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp v) h
      have hre_int : (⟪ComplexW12.toLp v, h⟫_ℂ).re =
          ∫ t in Ω, (⟪ComplexW12.toLp v t, h t⟫_ℂ).re := by
        rw [L2.inner_def]
        simpa [RCLike.re_to_complex] using (integral_re hf).symm
      rw [hre_int, ← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hre_grad, ComplexW12.toLp_apply_ae v, hψv,
        Lp.coeFn_sub (neumannSchrodingerOp μ Ω q hq u)
          (complexPotentialMulL2 μ Ω q hq u₀),
        Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))]
        with t hg hv0 hv1 hs hz
      have h0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) t = 0 := by
        rw [hval0]; exact hz
      have hvt1 : ComplexW12.toLp v t = 1 := by
        rw [hv0, ComplexW12.rePart_apply, ComplexW12.imPart_apply,
          ComplexW12.re_ofRealW1p ψ, ComplexW12.im_ofRealW1p ψ, hv1, h0]
        simp
      have hhs : h t = neumannSchrodingerOp μ Ω q hq u t -
          complexPotentialMulL2 μ Ω q hq u₀ t := hs
      rw [hg, hvt1, hinner1, hhs]
      simp only [Complex.sub_re, μ, Ω, u₀]
      ring
    have him0 : ∫ t in Ioo a b, TauCeti.W1p.gradient Wim t =
        -(⟪ComplexW12.toLp v, h⟫_ℂ).im := by
      have hf : Integrable (fun t ↦ ⟪ComplexW12.toLp v t, h t⟫_ℂ) (μ.restrict (Ω : Set ℝ)) :=
        L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp v) h
      have him_int : (⟪ComplexW12.toLp v, h⟫_ℂ).im =
          ∫ t in Ω, (⟪ComplexW12.toLp v t, h t⟫_ℂ).im := by
        rw [L2.inner_def]
        simpa [RCLike.im_to_complex] using (integral_im hf).symm
      rw [him_int, ← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [him_grad, ComplexW12.toLp_apply_ae v, hψv,
        Lp.coeFn_sub (neumannSchrodingerOp μ Ω q hq u)
          (complexPotentialMulL2 μ Ω q hq u₀),
        Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))]
        with t hg hv0 hv1 hs hz
      have h0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) t = 0 := by
        rw [hval0]; exact hz
      have hvt1 : ComplexW12.toLp v t = 1 := by
        rw [hv0, ComplexW12.rePart_apply, ComplexW12.imPart_apply,
          ComplexW12.re_ofRealW1p ψ, ComplexW12.im_ofRealW1p ψ, hv1, h0]
        simp
      have hhs : h t = neumannSchrodingerOp μ Ω q hq u t -
          complexPotentialMulL2 μ Ω q hq u₀ t := hs
      rw [hg, hvt1, hinner1, hhs]
      simp only [Complex.sub_im, μ, Ω, u₀]
      ring
    rw [hinner0, Complex.zero_re, neg_zero] at hre0
    rw [hinner0, Complex.zero_im, neg_zero] at him0
    exact ⟨hre0, him0⟩
  have hconst_pair := htest (TauCeti.W1p.const 1)
    (by
      rw [TauCeti.W1p.gradient_const]
      filter_upwards [Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))] with t ht
      exact ht)
    (by
      rw [TauCeti.W1p.value_const]
      filter_upwards [Lp.coeFn_const 2 (μ.restrict (Ω : Set ℝ)) (1 : ℝ)] with t ht
      exact ht)
  have hcoord_pair :
      ∫ t in Ioo a b, TauCeti.W1p.value Wre t = -∫ t in Ioo a b, t * TauCeti.W1p.gradient Wre t ∧
      ∫ t in Ioo a b, TauCeti.W1p.value Wim t =
        -∫ t in Ioo a b, t * TauCeti.W1p.gradient Wim t := by
    let ψ : TauCeti.W1p μ Ω 2 := TauCeti.W1p.intervalCoord (a := a) (b := b) (p := 2)
    let v : ComplexW12 μ Ω := ComplexW12.ofRealW1p ψ
    have hv := inner_neumannSchrodingerOp_apply μ Ω q hq u hx v
    rw [neumannSchrodingerForm_apply, hx] at hv
    have hv_lp : ⟪ComplexW12.toLp v, neumannSchrodingerOp μ Ω q hq u⟫_ℂ -
        ⟪ComplexW12.toLp v, complexPotentialMulL2 μ Ω q hq u₀⟫_ℂ =
        ⟪ComplexW12.toLp v, h⟫_ℂ := by rw [inner_sub_right]
    have hgrad_inner : ComplexW12.complexGradientForm μ Ω v x = ⟪ComplexW12.toLp v, h⟫_ℂ := by
      rw [← hv_lp]; exact eq_sub_of_add_eq hv.symm
    have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p μ Ω 2) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    have hL : ComplexW12.complexGradientForm μ Ω v x =
        ⟨∫ t in Ioo a b, TauCeti.W1p.value Wre t, ∫ t in Ioo a b, TauCeti.W1p.value Wim t⟩ := by
      rw [ComplexW12.complexGradientForm_eq_grad_inner, ComplexW12.reGrad_apply,
        ComplexW12.imGrad_apply, ComplexW12.re_ofRealW1p ψ, ComplexW12.im_ofRealW1p ψ, hg0]
      simp only [inner_zero_left, add_zero, sub_zero]
      rw [real_inner_L2_eq_Ioo hab.le, real_inner_L2_eq_Ioo hab.le]
      apply Complex.ext
      · dsimp only
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.gradient_intervalCoord (a := a) (b := b) (p := 2)] with t hg
        rw [hg, one_mul, hre_val]
      · dsimp only
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.gradient_intervalCoord (a := a) (b := b) (p := 2)] with t hg
        rw [hg, one_mul, him_val]
    have hR : ⟪ComplexW12.toLp v, h⟫_ℂ =
        ⟨-∫ t in Ioo a b, t * TauCeti.W1p.gradient Wre t,
         -∫ t in Ioo a b, t * TauCeti.W1p.gradient Wim t⟩ := by
      have hf : Integrable (fun t ↦ ⟪ComplexW12.toLp v t, h t⟫_ℂ) (μ.restrict (Ω : Set ℝ)) :=
        L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp v) h
      have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      have hinner_real (r : ℝ) (z : ℂ) : ⟪(r : ℂ), z⟫_ℂ = (r : ℂ) * z := by
        rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      rw [L2.inner_def]
      apply Complex.ext
      · have hre_int : (∫ t in Ω, ⟪ComplexW12.toLp v t, h t⟫_ℂ).re =
            ∫ t in Ω, (⟪ComplexW12.toLp v t, h t⟫_ℂ).re := by
          simpa [RCLike.re_to_complex] using (integral_re hf).symm
        rw [hre_int]; dsimp only; rw [← MeasureTheory.integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [ComplexW12.toLp_apply_ae v,
          TauCeti.W1p.value_intervalCoord (a := a) (b := b) (p := 2), hre_grad,
          Lp.coeFn_sub (neumannSchrodingerOp μ Ω q hq u)
            (complexPotentialMulL2 μ Ω q hq u₀),
          Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))]
          with t hvt hct hgt hs hz
        have h0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) t = 0 := by
          rw [hval0]; exact hz
        have hv_c : ComplexW12.toLp v t = (t : ℂ) := by
          rw [hvt, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofRealW1p ψ,
            ComplexW12.im_ofRealW1p ψ, hct, h0]
          simp
        have hhs : h t = neumannSchrodingerOp μ Ω q hq u t -
            complexPotentialMulL2 μ Ω q hq u₀ t := hs
        rw [hv_c, hinner_real, Complex.re_ofReal_mul, hgt, hhs]
        simp only [Complex.sub_re, μ, Ω, u₀]
        ring
      · have him_int : (∫ t in Ω, ⟪ComplexW12.toLp v t, h t⟫_ℂ).im =
            ∫ t in Ω, (⟪ComplexW12.toLp v t, h t⟫_ℂ).im := by
          simpa [RCLike.im_to_complex] using (integral_im hf).symm
        rw [him_int]; dsimp only; rw [← MeasureTheory.integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [ComplexW12.toLp_apply_ae v,
          TauCeti.W1p.value_intervalCoord (a := a) (b := b) (p := 2), him_grad,
          Lp.coeFn_sub (neumannSchrodingerOp μ Ω q hq u)
            (complexPotentialMulL2 μ Ω q hq u₀),
          Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set ℝ))]
          with t hvt hct hgt hs hz
        have h0 : TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) t = 0 := by
          rw [hval0]; exact hz
        have hv_c : ComplexW12.toLp v t = (t : ℂ) := by
          rw [hvt, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofRealW1p ψ,
            ComplexW12.im_ofRealW1p ψ, hct, h0]
          simp
        have hhs : h t = neumannSchrodingerOp μ Ω q hq u t -
            complexPotentialMulL2 μ Ω q hq u₀ t := hs
        rw [hv_c, hinner_real, Complex.im_ofReal_mul, hgt, hhs]
        simp only [Complex.sub_im, μ, Ω, u₀]
        ring
    rw [hL, hR, Complex.mk.injEq] at hgrad_inner
    exact hgrad_inner
  exact ⟨trace_eq_zero_of_test_one_and_coord hab Wre hconst_pair.1 hcoord_pair.1,
    trace_eq_zero_of_test_one_and_coord hab Wim hconst_pair.2 hcoord_pair.2⟩

/-- Converse Neumann boundary condition on `(a, b)`: if `u ∈ dom(neumannSchrodingerOp)` with
`toLp x = u`, and `x.reGrad`, `x.imGrad` agree almost everywhere on `(a, b)` with a continuous
function `w : ℝ → ℂ` on `[a, b]`, then `w a = 0` and `w b = 0`. -/
theorem continuousOn_grad_endpoints_eq_zero_of_mem_neumannSchrodingerOp_domain {a b : ℝ}
    (hab : a < b) (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioo a b)))
    {u : Lp ℂ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    (hu : u ∈ (neumannSchrodingerOp volume ⟨Ioo a b, isOpen_Ioo⟩ q hq).domain)
    {x : ComplexW12 volume ⟨Ioo a b, isOpen_Ioo⟩} (hx : ComplexW12.toLp x = u)
    {w : ℝ → ℂ} (hw : ContinuousOn w (Icc a b))
    (hre : x.reGrad =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (w t).re)
    (him : x.imGrad =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (w t).im) :
    w a = 0 ∧ w b = 0 := by
  obtain ⟨Wre, Wim, hre_val, him_val, hre_grad, him_grad⟩ :=
    exists_w12_grad_of_mem_neumannSchrodingerOp_domain_Ioo q hq ⟨u, hu⟩ hx
  obtain ⟨htr_re, htr_im⟩ := intervalTraceL_grad_eq_zero_of_mem_neumannSchrodingerOp_domain_Ioo
    hab q hq ⟨u, hu⟩ hx hre_val him_val hre_grad him_grad
  let wreC : C(Icc a b, ℝ) :=
    ⟨fun t ↦ (w t.val).re, (Complex.continuous_re.comp_continuousOn hw).domRestrict⟩
  have hwreC (t : Icc a b) : wreC t = (w t.val).re := rfl
  let wimC : C(Icc a b, ℝ) :=
    ⟨fun t ↦ (w t.val).im, (Complex.continuous_im.comp_continuousOn hw).domRestrict⟩
  have hwimC (t : Icc a b) : wimC t = (w t.val).im := rfl
  have hrep_re : TauCeti.W1p.intervalRepresentativeL hab Wre = wreC := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab Wre wreC).2
    have hae : TauCeti.W1p.value Wre =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (w t).re := by
      rw [hre_val]; exact hre
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [hwreC, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have hrep_im : TauCeti.W1p.intervalRepresentativeL hab Wim = wimC := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab Wim wimC).2
    have hae : TauCeti.W1p.value Wim =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (w t).im := by
      rw [him_val]; exact him
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [hwimC, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    exact ht
  rw [TauCeti.W1p.intervalTraceL_apply, hrep_re] at htr_re
  rw [TauCeti.W1p.intervalTraceL_apply, hrep_im] at htr_im
  exact ⟨Complex.ext (congrArg Prod.fst htr_re) (congrArg Prod.fst htr_im),
    Complex.ext (congrArg Prod.snd htr_re) (congrArg Prod.snd htr_im)⟩

end BoundedIntervalConverse

section HalfLineForward

private lemma opens_Ioo_le_Ioi {a b : ℝ} :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioi a, isOpen_Ioi⟩ :=
  fun _ h ↦ h.1

private lemma tendsto_sq_intervalRepresentative_atTop_eq_zero {a : ℝ}
    (v : TauCeti.W1p volume ⟨Ioi a, isOpen_Ioi⟩ 2) :
    let v_rep : ℝ → ℝ := fun b ↦
      if h : a < b then TauCeti.W1p.intervalRepresentativeL h
        (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b)) v)
        ⟨b, right_mem_Icc.2 h.le⟩
      else 0
    v_rep =ᵐ[volume.restrict (Ioi a)] TauCeti.W1p.value v ∧ Tendsto v_rep atTop (𝓝 0) := by
  intro v_rep
  let c0 : ℝ := TauCeti.W1p.intervalRepresentativeL (lt_add_one a)
    (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := a + 1)) v)
    ⟨a, left_mem_Icc.2 (lt_add_one a).le⟩
  have hcompat : ∀ {b₁ b₂ : ℝ} (hb₁ : a < b₁) (hb₂ : a < b₂) (h12 : b₁ ≤ b₂)
      (t : ℝ) (ht : t ∈ Icc a b₁),
      TauCeti.W1p.intervalRepresentativeL hb₂
        (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b₂)) v)
        ⟨t, ⟨ht.1, ht.2.trans h12⟩⟩ =
      TauCeti.W1p.intervalRepresentativeL hb₁
        (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b₁)) v) ⟨t, ht⟩ := by
    intro b₁ b₂ hb₁ hb₂ h12 t ht
    let v₁ := TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b₁)) v
    let v₂ := TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b₂)) v
    let r₁ := TauCeti.W1p.intervalRepresentativeL hb₁ v₁
    let r₂ := TauCeti.W1p.intervalRepresentativeL hb₂ v₂
    have hae : (fun s ↦ r₂ (projIcc a b₂ hb₂.le s)) =ᵐ[volume.restrict (Ioo a b₁)]
        fun s ↦ r₁ (projIcc a b₁ hb₁.le s) := by
      have hv₂_ae : TauCeti.W1p.value v₂ =ᵐ[volume.restrict (Ioo a b₁)] TauCeti.W1p.value v :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl h12)
          (TauCeti.W1p.value_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b₂)) v)
      have hv₁_ae : TauCeti.W1p.value v₁ =ᵐ[volume.restrict (Ioo a b₁)] TauCeti.W1p.value v :=
        TauCeti.W1p.value_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b₁)) v
      have hr₂_ae : (fun s ↦ r₂ (projIcc a b₂ hb₂.le s)) =ᵐ[volume.restrict (Ioo a b₁)]
          TauCeti.W1p.value v₂ :=
        EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl h12)
            (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hb₂ v₂))
      have hr₁_ae : (fun s ↦ r₁ (projIcc a b₁ hb₁.le s)) =ᵐ[volume.restrict (Ioo a b₁)]
          TauCeti.W1p.value v₁ :=
        EventuallyEq.symm (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hb₁ v₁)
      exact hr₂_ae.trans (hv₂_ae.trans (hv₁_ae.symm.trans hr₁_ae.symm))
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    have heq := Measure.eqOn_Icc_of_ae_eq volume hb₁.ne hae
      (r₂.continuous.comp continuous_projIcc).continuousOn
      (r₁.continuous.comp continuous_projIcc).continuousOn ht
    simpa only [projIcc_of_mem hb₂.le ⟨ht.1, ht.2.trans h12⟩, projIcc_of_mem hb₁.le ht] using heq
  have ha_const : ∀ {b : ℝ} (hb : a < b),
      TauCeti.W1p.intervalRepresentativeL hb
        (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b)) v)
        ⟨a, left_mem_Icc.2 hb.le⟩ = c0 := by
    intro b hb
    rcases le_or_gt b (a + 1) with hba | hab1
    · exact (hcompat hb (lt_add_one a) hba a (left_mem_Icc.2 hb.le)).symm
    · exact hcompat (lt_add_one a) hb hab1.le a (left_mem_Icc.2 (lt_add_one a).le)
  have hv_ae : v_rep =ᵐ[volume.restrict (Ioi a)] TauCeti.W1p.value v := by
    have hcov : (⋃ n : ℕ, Ioo a (a + n + 1)) = Ioi a := by
      ext t
      simp only [mem_iUnion, mem_Ioo, mem_Ioi]
      refine ⟨fun ⟨_, h, _⟩ ↦ h, fun ht ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
      exact ⟨n, ht, by linarith⟩
    have hn_ae : ∀ n : ℕ, v_rep =ᵐ[volume.restrict (Ioo a (a + n + 1))] TauCeti.W1p.value v := by
      intro n
      have hbn : a < a + n + 1 := by linarith
      have hrn := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hbn
        (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := a + n + 1)) v)
      have hvn := TauCeti.W1p.value_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := a + n + 1)) v
      filter_upwards [hrn, hvn, ae_restrict_mem measurableSet_Ioo] with t hrt hvt hmem
      have ht1 : a < t := hmem.1
      have ht2 : t ≤ a + n + 1 := hmem.2.le
      have hrep_eq : v_rep t = TauCeti.W1p.intervalRepresentativeL hbn
          (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := a + n + 1)) v)
          ⟨t, ⟨ht1.le, ht2⟩⟩ := by
        have hdif : v_rep t = TauCeti.W1p.intervalRepresentativeL ht1
            (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := t)) v)
            ⟨t, right_mem_Icc.2 ht1.le⟩ := by
          change (if h : a < t then _ else 0) = _
          split_ifs
          rfl
        rw [hdif]
        exact (hcompat ht1 hbn ht2 t (right_mem_Icc.2 ht1.le)).symm
      rw [hrep_eq, ← hvt]
      simpa only [projIcc_of_mem hbn.le ⟨ht1.le, ht2⟩] using hrt.symm
    rw [EventuallyEq, ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
    have hsub : {t | ¬v_rep t = TauCeti.W1p.value v t} ∩ Ioi a =
        ⋃ n : ℕ, {t | ¬v_rep t = TauCeti.W1p.value v t} ∩ Ioo a (a + n + 1) := by
      rw [← inter_iUnion, hcov]
    rw [hsub]
    refine measure_iUnion_null fun n ↦ ?_
    have hn := ae_iff.mp (hn_ae n)
    rwa [Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet] at hn
  have hsq_eq : ∀ b : ℝ, a < b →
      v_rep b ^ 2 - c0 ^ 2 =
        2 * ∫ t in a..b, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t := by
    intro b hb
    let vb := TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b)) v
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hb vb vb
    have htr := ha_const hb
    have hleft : ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL hb vb (projIcc a b hb.le t) *
        TauCeti.W1p.gradient vb t =
        ∫ t in a..b, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t := by
      rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hb vb,
        TauCeti.W1p.value_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b)) v,
        TauCeti.W1p.gradient_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b)) v]
        with t hrep hval hgr
      rw [← hrep, hval, hgr]
    have hright : ∫ t in a..b, TauCeti.W1p.gradient vb t *
        TauCeti.W1p.intervalRepresentativeL hb vb (projIcc a b hb.le t) =
        ∫ t in a..b, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t := by
      rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hb vb,
        TauCeti.W1p.value_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b)) v,
        TauCeti.W1p.gradient_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b)) v]
        with t hrep hval hgr
      rw [← hrep, hval, hgr, mul_comm]
    rw [hleft, hright, TauCeti.W1p.intervalTraceL_apply, htr] at hibp
    have hvrep : v_rep b =
        TauCeti.W1p.intervalRepresentativeL hb vb ⟨b, right_mem_Icc.2 hb.le⟩ := by
      change (if h : a < b then _ else 0) = _
      split_ifs
      rfl
    rw [hvrep]
    linarith
  have hint_prod : IntegrableOn (fun t ↦ TauCeti.W1p.value v t * TauCeti.W1p.gradient v t)
      (Ioi a) :=
    (Lp.memLp (TauCeti.W1p.value v)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient v))
  have hlim_int : Tendsto
      (fun b ↦ c0 ^ 2 + 2 * ∫ t in a..b, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t)
      atTop (𝓝 (c0 ^ 2 + 2 * ∫ t in Ioi a, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi a hint_prod tendsto_id))
  have hlim_sq : Tendsto (fun b ↦ v_rep b ^ 2) atTop
      (𝓝 (c0 ^ 2 + 2 * ∫ t in Ioi a, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t)) := by
    refine hlim_int.congr' ?_
    filter_upwards [Ioi_mem_atTop a] with b hb
    linarith [hsq_eq b hb]
  have hint_sq : IntegrableOn (fun t ↦ v_rep t ^ 2) (Ioi a) := by
    have hv2 : IntegrableOn (fun t ↦ TauCeti.W1p.value v t ^ 2) (Ioi a) :=
      (Lp.memLp (TauCeti.W1p.value v)).integrable_sq
    refine hv2.congr ?_
    filter_upwards [hv_ae] with t ht
    rw [ht]
  have hL0 : c0 ^ 2 + 2 * ∫ t in Ioi a, TauCeti.W1p.value v t * TauCeti.W1p.gradient v t = 0 := by
    refine IntegrableAtFilter.eq_zero_of_tendsto
      ⟨Ioi a, Ioi_mem_atTop a, hint_sq⟩ ?_ hlim_sq
    intro s hs
    rcases mem_atTop_sets.mp hs with ⟨M, hM⟩
    rw [← top_le_iff, ← Real.volume_Ici (a := M)]
    exact measure_mono hM
  rw [hL0] at hlim_sq
  have hlim0 : Tendsto v_rep atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hsq_ev := (Metric.tendsto_nhds.mp hlim_sq) (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [hsq_ev] with b hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hb
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_abs (v_rep b), abs_nonneg (v_rep b)]
  exact ⟨hv_ae, hlim0⟩

private lemma integral_Ioi_grad_mul_deriv_of_zero_left {a : ℝ}
    (v : TauCeti.W1p volume ⟨Ioi a, isOpen_Ioi⟩ 2) {d d' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Ici a)) (hd_deriv : ∀ t ∈ Ioi a, HasDerivAt d (d' t) t)
    (hda : d a = 0) (hd_lp : MemLp d 2 (volume.restrict (Ioi a)))
    (hd'_lp : MemLp d' 2 (volume.restrict (Ioi a))) :
    ∫ t in Ioi a, TauCeti.W1p.gradient v t * d t =
      -∫ t in Ioi a, TauCeti.W1p.value v t * d' t := by
  let v_rep : ℝ → ℝ := fun b ↦
    if h : a < b then TauCeti.W1p.intervalRepresentativeL h
      (TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b)) v)
      ⟨b, right_mem_Icc.2 h.le⟩
    else 0
  have ⟨hv_ae, hv_top⟩ := tendsto_sq_intervalRepresentative_atTop_eq_zero v
  have hd_sq_deriv : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ d s ^ 2) (2 * d t * d' t) t := by
    intro t ht
    convert ((hd_deriv t ht).pow 2) using 1
    ring
  have hd_2dd' : IntegrableOn (fun t ↦ 2 * d t * d' t) (Ioi a) :=
    ((hd_lp.integrable_mul hd'_lp).const_mul 2).congr
      (ae_of_all _ fun t ↦ by simp [mul_assoc])
  have hd_top_sq : Tendsto (fun t ↦ d t ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd_sq_deriv hd_2dd' hd_lp.integrable_sq
  have hd_top : Tendsto d atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp hd_top_sq) (ε ^ 2) (sq_pos_of_pos hε)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (d t)]
  have hint_gd : IntegrableOn (fun t ↦ TauCeti.W1p.gradient v t * d t) (Ioi a) :=
    (Lp.memLp (TauCeti.W1p.gradient v)).integrable_mul hd_lp
  have hint_vd' : IntegrableOn (fun t ↦ TauCeti.W1p.value v t * d' t) (Ioi a) :=
    (Lp.memLp (TauCeti.W1p.value v)).integrable_mul hd'_lp
  have hlimL := intervalIntegral_tendsto_integral_Ioi a hint_gd tendsto_id
  have hlimR := (intervalIntegral_tendsto_integral_Ioi a hint_vd' tendsto_id).neg
  have hbdry : Tendsto (fun b ↦ d b * v_rep b) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd_top.mul hv_top
  have hsub : ∀ᶠ b in atTop,
      ∫ t in a..b, TauCeti.W1p.gradient v t * d t =
        d b * v_rep b - ∫ t in a..b, TauCeti.W1p.value v t * d' t := by
    filter_upwards [Ioi_mem_atTop a] with b (hb : a < b)
    have hD_lp : MemLp d 2 (volume.restrict (Ioo a b)) :=
      hd_lp.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    have hD'_lp : MemLp d' 2 (volume.restrict (Ioo a b)) :=
      hd'_lp.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    obtain ⟨D, hDv, hDg⟩ := exists_w12_of_hasDerivAt ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ht ↦ hd_deriv t ht.1) hD_lp hD'_lp
    let vb := TauCeti.W1p.restrictL (opens_Ioo_le_Ioi (a := a) (b := b)) v
    let dMap : C(Icc a b, ℝ) := ⟨d ∘ Subtype.val, (hd_cont.mono Icc_subset_Ici_self).domRestrict⟩
    have hdMap (t : Icc a b) : dMap t = d t.1 := rfl
    have hrepD : TauCeti.W1p.intervalRepresentativeL hb D = dMap := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hb D dMap).2
      filter_upwards [hDv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [hdMap, projIcc_of_mem hb.le (Ioo_subset_Icc_self hmem)]
      exact ht
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hb D vb
    rw [TauCeti.W1p.intervalTraceL_apply, hrepD] at hibp
    have hL : ∫ t in a..b, TauCeti.W1p.gradient v t * d t =
        ∫ t in a..b, dMap (projIcc a b hb.le t) * TauCeti.W1p.gradient vb t := by
      rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b)) v,
        ae_restrict_mem measurableSet_Ioo] with t hg hmem
      rw [hdMap, projIcc_of_mem hb.le (Ioo_subset_Icc_self hmem), hg, mul_comm]
    have hR : ∫ t in a..b, TauCeti.W1p.value v t * d' t =
        ∫ t in a..b, TauCeti.W1p.gradient D t *
          TauCeti.W1p.intervalRepresentativeL hb vb (projIcc a b hb.le t) := by
      rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hDg, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hb vb,
        TauCeti.W1p.value_restrictL_ae (opens_Ioo_le_Ioi (a := a) (b := b)) v]
        with t hg hv1 hv2
      rw [hg, ← hv1, hv2, mul_comm]
    have hvrep : v_rep b =
        TauCeti.W1p.intervalRepresentativeL hb vb ⟨b, right_mem_Icc.2 hb.le⟩ := by
      change (if h : a < b then _ else 0) = _
      split_ifs
      rfl
    rw [hL, hR, hibp, hdMap, hdMap, hda, TauCeti.W1p.intervalTraceL_apply, hvrep]
    ring
  have hlim_rhs : Tendsto (fun b ↦ d b * v_rep b - ∫ t in a..b, TauCeti.W1p.value v t * d' t)
      atTop (𝓝 (-∫ t in Ioi a, TauCeti.W1p.value v t * d' t)) := by
    simpa only [zero_sub, id_def] using
      hbdry.sub (intervalIntegral_tendsto_integral_Ioi a hint_vd' tendsto_id)
  exact tendsto_nhds_unique (hlimL.congr' hsub) hlim_rhs

private lemma complexGradientForm_eq_neg_ddu_inner_Ioi {a : ℝ} {du ddu : ℝ → ℂ}
    (hdu_cont : ContinuousOn du (Ici a)) (hddu_deriv : ∀ t ∈ Ioi a, HasDerivAt du (ddu t) t)
    (ha0 : du a = 0) (hdu_lp : MemLp du 2 (volume.restrict (Ioi a)))
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioi a)))
    {U : ComplexW12 volume ⟨Ioi a, isOpen_Ioi⟩}
    (hUre : ComplexW12.reGrad U =ᵐ[volume.restrict (Ioi a)] fun t ↦ (du t).re)
    (hUim : ComplexW12.imGrad U =ᵐ[volume.restrict (Ioi a)] fun t ↦ (du t).im)
    (v : ComplexW12 volume ⟨Ioi a, isOpen_Ioi⟩) :
    ComplexW12.complexGradientForm volume ⟨Ioi a, isOpen_Ioi⟩ v U =
      ⟪ComplexW12.toLp v, (-hddu_lp.toLp ddu)⟫_ℂ := by
  let Ω : Opens ℝ := ⟨Ioi a, isOpen_Ioi⟩
  have ⟨hdu_re_lp, hdu_im_lp⟩ := memLp_real_of_complex hdu_lp
  have ⟨hddu_re_lp, hddu_im_lp⟩ := memLp_real_of_complex hddu_lp
  have hdu_re_deriv : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ (du s).re) (ddu t).re t := fun t ht ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hddu_deriv t ht)
  have hdu_im_deriv : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ (du s).im) (ddu t).im t := fun t ht ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hddu_deriv t ht)
  have ha_re : (du a).re = 0 := by rw [ha0, Complex.zero_re]
  have ha_im : (du a).im = 0 := by rw [ha0, Complex.zero_im]
  have hpair (w : TauCeti.W1p volume Ω 2) {d d' : ℝ → ℝ}
      {gW : Lp ℝ 2 (volume.restrict (Ω : Set ℝ))}
      (hgW : gW =ᵐ[volume.restrict (Ioi a)] d) (hdc : ContinuousOn d (Ici a))
      (hdd : ∀ t ∈ Ioi a, HasDerivAt d (d' t) t) (hda : d a = 0)
      (hdlp : MemLp d 2 (volume.restrict (Ioi a))) (hd'lp : MemLp d' 2 (volume.restrict (Ioi a))) :
      ⟪TauCeti.W1p.gradient w, gW⟫_ℝ = -∫ t in Ioi a, TauCeti.W1p.value w t * d' t := by
    rw [L2.inner_def]
    change ∫ t in Ioi a, ⟪TauCeti.W1p.gradient w t, gW t⟫_ℝ = _
    have h1 : ∫ t in Ioi a, ⟪TauCeti.W1p.gradient w t, gW t⟫_ℝ =
        ∫ t in Ioi a, TauCeti.W1p.gradient w t * d t := by
      refine integral_congr_ae ?_
      filter_upwards [hgW] with t ht
      rw [RCLike.inner_apply, ht, conj_trivial, mul_comm]
    rw [h1]
    exact integral_Ioi_grad_mul_deriv_of_zero_left w hdc hdd hda hdlp hd'lp
  have hre_re := hpair v.re hUre (Complex.continuous_re.comp_continuousOn hdu_cont) hdu_re_deriv
    ha_re hdu_re_lp hddu_re_lp
  have him_im := hpair v.im hUim (Complex.continuous_im.comp_continuousOn hdu_cont) hdu_im_deriv
    ha_im hdu_im_lp hddu_im_lp
  have hre_im := hpair v.re hUim (Complex.continuous_im.comp_continuousOn hdu_cont) hdu_im_deriv
    ha_im hdu_im_lp hddu_im_lp
  have him_re := hpair v.im hUre (Complex.continuous_re.comp_continuousOn hdu_cont) hdu_re_deriv
    ha_re hdu_re_lp hddu_re_lp
  have hrhs : ⟪ComplexW12.toLp v, (-hddu_lp.toLp ddu)⟫_ℂ =
      ⟨-(∫ t in Ioi a, TauCeti.W1p.value v.re t * (ddu t).re) +
          -(∫ t in Ioi a, TauCeti.W1p.value v.im t * (ddu t).im),
        -(∫ t in Ioi a, TauCeti.W1p.value v.re t * (ddu t).im) -
          -(∫ t in Ioi a, TauCeti.W1p.value v.im t * (ddu t).re)⟩ := by
    have hvre := Lp.memLp (TauCeti.W1p.value v.re)
    have hvim := Lp.memLp (TauCeti.W1p.value v.im)
    have hint1 : Integrable (fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).re))
        (volume.restrict (Ioi a)) := (hvre.integrable_mul hddu_re_lp).neg
    have hint2 : Integrable (fun t ↦ -(TauCeti.W1p.value v.im t * (ddu t).im))
        (volume.restrict (Ioi a)) := (hvim.integrable_mul hddu_im_lp).neg
    have hint3 : Integrable (fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).im))
        (volume.restrict (Ioi a)) := (hvre.integrable_mul hddu_im_lp).neg
    have hint4 : Integrable (fun t ↦ -(TauCeti.W1p.value v.im t * (ddu t).re))
        (volume.restrict (Ioi a)) := (hvim.integrable_mul hddu_re_lp).neg
    have hf : Integrable (fun t ↦ ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ)
        (volume.restrict (Ioi a)) :=
      L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp v) (-hddu_lp.toLp ddu)
    rw [L2.inner_def]
    change (∫ t in Ioi a, ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ) = _
    apply Complex.ext
    · have hre_int : (∫ t in Ioi a, ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).re =
          ∫ t in Ioi a, (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).re := by
        simpa [RCLike.re_to_complex] using (integral_re hf).symm
      have heq : (fun t ↦ (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).re) =ᵐ[
          volume.restrict (Ioi a)]
          fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).re) +
            -(TauCeti.W1p.value v.im t * (ddu t).im) := by
        filter_upwards [ComplexW12.toLp_apply_ae v, Lp.coeFn_neg (hddu_lp.toLp ddu),
          hddu_lp.coeFn_toLp] with t hv hn hd
        rw [hv, ComplexW12.rePart_apply, ComplexW12.imPart_apply, RCLike.inner_apply, hn,
          Pi.neg_apply, hd]
        simp [Complex.mul_re]; ring
      rw [hre_int, integral_congr_ae heq, integral_add hint1 hint2]
      simp only [MeasureTheory.integral_neg]
    · have him_int : (∫ t in Ioi a, ⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).im =
          ∫ t in Ioi a, (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).im := by
        simpa [RCLike.im_to_complex] using (integral_im hf).symm
      have heq : (fun t ↦ (⟪ComplexW12.toLp v t, (-hddu_lp.toLp ddu) t⟫_ℂ).im) =ᵐ[
          volume.restrict (Ioi a)]
          fun t ↦ -(TauCeti.W1p.value v.re t * (ddu t).im) -
            -(TauCeti.W1p.value v.im t * (ddu t).re) := by
        filter_upwards [ComplexW12.toLp_apply_ae v, Lp.coeFn_neg (hddu_lp.toLp ddu),
          hddu_lp.coeFn_toLp] with t hv hn hd
        rw [hv, ComplexW12.rePart_apply, ComplexW12.imPart_apply, RCLike.inner_apply, hn,
          Pi.neg_apply, hd]
        simp [Complex.mul_im]; ring
      rw [him_int, integral_congr_ae heq, integral_sub hint3 hint4]
      simp only [MeasureTheory.integral_neg]
  rw [ComplexW12.complexGradientForm_eq_grad_inner, ComplexW12.reGrad_apply,
    ComplexW12.imGrad_apply, hre_re, him_im, hre_im, him_re, ← hrhs]

/-- Forward classical-to-operator bridge on a half-line `(a, ∞)`: if `u, du, ddu ∈ L²(a, ∞)` with
`u' = du`, `du ∈ C([a, ∞))`, `du a = 0`, and `du' = ddu` on `(a, ∞)`, then any `U ∈ L²(a, ∞)`
agreeing a.e. with `u` belongs to `dom(neumannSchrodingerOp)`. -/
theorem mem_neumannSchrodingerOp_domain_of_Ioi {a : ℝ}
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioi a))) {u du ddu : ℝ → ℂ}
    (hdu_deriv : ∀ t ∈ Ioi a, HasDerivAt u (du t) t) (hdu_cont : ContinuousOn du (Ici a))
    (ha0 : du a = 0) (hddu_deriv : ∀ t ∈ Ioi a, HasDerivAt du (ddu t) t)
    (hu_lp : MemLp u 2 (volume.restrict (Ioi a))) (hdu_lp : MemLp du 2 (volume.restrict (Ioi a)))
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioi a)))
    {U : Lp ℂ 2 (volume.restrict ((⟨Ioi a, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ))}
    (hU : U =ᵐ[volume.restrict (Ioi a)] u) :
    U ∈ (neumannSchrodingerOp volume ⟨Ioi a, isOpen_Ioi⟩ q hq).domain := by
  let Ω : Opens ℝ := ⟨Ioi a, isOpen_Ioi⟩
  have hu_lp' : MemLp u 2 (volume.restrict (Ω : Set ℝ)) := hu_lp
  have hdu_lp' : MemLp du 2 (volume.restrict (Ω : Set ℝ)) := hdu_lp
  have hddu_lp' : MemLp ddu 2 (volume.restrict (Ω : Set ℝ)) := hddu_lp
  obtain ⟨Uw, hUw_val, hUw_re, hUw_im⟩ :=
    exists_complexW12_of_hasDerivAt Ω hdu_deriv hu_lp' hdu_lp'
  have hUw_eq : ComplexW12.toLp Uw = U := Lp.ext (hUw_val.trans hU.symm)
  rw [mem_neumannSchrodingerOp_domain_iff]
  refine ⟨Uw, hUw_eq, -hddu_lp'.toLp ddu + complexPotentialMulL2 volume Ω q hq U, fun v ↦ ?_⟩
  rw [neumannSchrodingerForm_apply, hUw_eq, inner_add_right,
    complexGradientForm_eq_neg_ddu_inner_Ioi hdu_cont hddu_deriv ha0 hdu_lp hddu_lp hUw_re hUw_im v]

/-- Operator evaluation formula on a half-line `(a, ∞)`: `A_q U =ᵐ -u'' + q u`. -/
theorem neumannSchrodingerOp_apply_ae_of_Ioi {a : ℝ}
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioi a))) {u du ddu : ℝ → ℂ}
    (hdu_deriv : ∀ t ∈ Ioi a, HasDerivAt u (du t) t) (hdu_cont : ContinuousOn du (Ici a))
    (ha0 : du a = 0) (hddu_deriv : ∀ t ∈ Ioi a, HasDerivAt du (ddu t) t)
    (hu_lp : MemLp u 2 (volume.restrict (Ioi a))) (hdu_lp : MemLp du 2 (volume.restrict (Ioi a)))
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioi a)))
    {U : Lp ℂ 2 (volume.restrict ((⟨Ioi a, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ))}
    (hU : U =ᵐ[volume.restrict (Ioi a)] u)
    (hmem : U ∈ (neumannSchrodingerOp volume ⟨Ioi a, isOpen_Ioi⟩ q hq).domain) :
    neumannSchrodingerOp volume ⟨Ioi a, isOpen_Ioi⟩ q hq ⟨U, hmem⟩ =ᵐ[
        volume.restrict (Ioi a)]
      fun t ↦ -ddu t + (q t : ℂ) * u t := by
  let Ω : Opens ℝ := ⟨Ioi a, isOpen_Ioi⟩
  have hu_lp' : MemLp u 2 (volume.restrict (Ω : Set ℝ)) := hu_lp
  have hdu_lp' : MemLp du 2 (volume.restrict (Ω : Set ℝ)) := hdu_lp
  have hddu_lp' : MemLp ddu 2 (volume.restrict (Ω : Set ℝ)) := hddu_lp
  obtain ⟨Uw, hUw_val, hUw_re, hUw_im⟩ :=
    exists_complexW12_of_hasDerivAt Ω hdu_deriv hu_lp' hdu_lp'
  have hUw_eq : ComplexW12.toLp Uw = U := Lp.ext (hUw_val.trans hU.symm)
  let f : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
    -hddu_lp'.toLp ddu + complexPotentialMulL2 volume Ω q hq U
  have hf_eq : neumannSchrodingerOp volume Ω q hq ⟨U, hmem⟩ = f := by
    refine sub_eq_zero.mp (eq_zero_of_forall_toLp_inner_eq_zero_1d fun v ↦ ?_)
    rw [inner_sub_right, inner_neumannSchrodingerOp_apply volume Ω q hq ⟨U, hmem⟩ hUw_eq v,
      neumannSchrodingerForm_apply, hUw_eq,
      complexGradientForm_eq_neg_ddu_inner_Ioi hdu_cont hddu_deriv ha0 hdu_lp hddu_lp
        hUw_re hUw_im v,
      inner_add_right, sub_self]
  rw [hf_eq]
  filter_upwards [Lp.coeFn_add (-hddu_lp'.toLp ddu) (complexPotentialMulL2 volume Ω q hq U),
    Lp.coeFn_neg (hddu_lp'.toLp ddu), hddu_lp'.coeFn_toLp,
    complexPotentialMulL2_apply_ae volume Ω hq U, hU] with t hadd hneg hddu hmq hut
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hddu, hmq, hut]

/-- Half-line resolvent identification on `(a, ∞)`: if `-u'' + (q + λ) u = g` a.e. on `(a, ∞)` with
`u'(a) = 0`, `u, u', u'' ∈ L²(a, ∞)`, and `-λ ∈ resolventSet(A_q)`, then `R_q(λ) G =ᵐ u`. -/
theorem neumannSchrodingerResolvent_eq_ae_of_Ioi {a : ℝ}
    (q : ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (Ioi a))) {u du ddu g : ℝ → ℂ}
    (hdu_deriv : ∀ t ∈ Ioi a, HasDerivAt u (du t) t) (hdu_cont : ContinuousOn du (Ici a))
    (ha0 : du a = 0) (hddu_deriv : ∀ t ∈ Ioi a, HasDerivAt du (ddu t) t)
    (hu_lp : MemLp u 2 (volume.restrict (Ioi a))) (hdu_lp : MemLp du 2 (volume.restrict (Ioi a)))
    (hddu_lp : MemLp ddu 2 (volume.restrict (Ioi a)))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp volume ⟨Ioi a, isOpen_Ioi⟩ q hq).resolventSet)
    (hpde : ∀ᵐ t ∂volume.restrict (Ioi a), -ddu t + (q t : ℂ) * u t + lam * u t = g t)
    {G : Lp ℂ 2 (volume.restrict ((⟨Ioi a, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ))}
    (hG : G =ᵐ[volume.restrict (Ioi a)] g) :
    neumannSchrodingerResolvent volume ⟨Ioi a, isOpen_Ioi⟩ q hq lam G =ᵐ[
        volume.restrict (Ioi a)] u := by
  let Ω : Opens ℝ := ⟨Ioi a, isOpen_Ioi⟩
  have hu_lp' : MemLp u 2 (volume.restrict (Ω : Set ℝ)) := hu_lp
  let U : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := hu_lp'.toLp u
  have hU : U =ᵐ[volume.restrict (Ω : Set ℝ)] u := hu_lp'.coeFn_toLp
  have hmem := mem_neumannSchrodingerOp_domain_of_Ioi q hq hdu_deriv hdu_cont ha0 hddu_deriv
    hu_lp hdu_lp hddu_lp hU
  have hop := neumannSchrodingerOp_apply_ae_of_Ioi q hq hdu_deriv hdu_cont ha0 hddu_deriv
    hu_lp hdu_lp hddu_lp hU hmem
  have heqG : neumannSchrodingerOp volume Ω q hq ⟨U, hmem⟩ + lam • U = G := Lp.ext <| by
    filter_upwards [Lp.coeFn_add (neumannSchrodingerOp volume Ω q hq ⟨U, hmem⟩) (lam • U),
      Lp.coeFn_smul lam U, hop, hU, hpde, hG] with t ha hs hA hu hp hg
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hA, hu, hp, hg]
  have hres := neumannSchrodingerResolvent_apply_add_smul volume Ω q hq hlam ⟨U, hmem⟩
  rw [heqG] at hres
  exact hres.symm ▸ hU

end HalfLineForward

section Witnesses

/-- Positive eigenmode witness on `(0, 1)`: `u(x) = cos (π x)` belongs to
`dom(neumannLaplacian)` and satisfies `neumannLaplacian u = π² u` almost everywhere. -/
theorem cos_pi_mem_neumannLaplacian_domain_Ioo_zero_one :
    let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    ∃ U : Lp ℂ 2 (volume.restrict Ω),
      (U =ᵐ[volume.restrict Ω] fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)) ∧
      ∃ hU : U ∈ (neumannLaplacian volume Ω).domain,
        neumannLaplacian volume Ω ⟨U, hU⟩ =ᵐ[volume.restrict Ω]
          fun x ↦ ((Real.pi ^ 2 : ℝ) : ℂ) * (Real.cos (Real.pi * x) : ℂ) := by
  intro Ω
  let u : ℝ → ℂ := fun x ↦ (Real.cos (Real.pi * x) : ℂ)
  let U : Lp ℂ 2 (volume.restrict Ω) :=
    (memLp_continuousOn_Ioo (a := 0) (b := 1) (by fun_prop)).toLp u
  let du : ℝ → ℂ := fun x ↦ ((-(Real.pi * Real.sin (Real.pi * x)) : ℝ) : ℂ)
  let ddu : ℝ → ℂ := fun x ↦ ((-(Real.pi ^ 2 * Real.cos (Real.pi * x)) : ℝ) : ℂ)
  have hdu : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (du t) t := fun t _ ↦ by
    have hr : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
        (-(Real.pi * Real.sin (Real.pi * t))) t := by
      have hm : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul Real.pi
      have hc : -Real.sin (Real.pi * t) * Real.pi = -(Real.pi * Real.sin (Real.pi * t)) := by
        ring
      rw [← hc]
      exact (Real.hasDerivAt_cos (Real.pi * t)).comp t hm
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hddu : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt du (ddu t) t := fun t _ ↦ by
    have hr : HasDerivAt (fun x : ℝ ↦ -(Real.pi * Real.sin (Real.pi * x)))
        (-(Real.pi ^ 2 * Real.cos (Real.pi * t))) t := by
      have hm : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul Real.pi
      have hc : -(Real.pi * (Real.cos (Real.pi * t) * Real.pi)) =
          -(Real.pi ^ 2 * Real.cos (Real.pi * t)) := by
        ring
      rw [← hc]
      exact (((Real.hasDerivAt_sin (Real.pi * t)).comp t hm).const_mul Real.pi).neg
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hU_ae : U =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u :=
    (memLp_continuousOn_Ioo (a := 0) (b := 1) (by fun_prop)).coeFn_toLp
  have hmem : U ∈ (neumannSchrodingerOp volume Ω (0 : ℝ → ℝ) MemLp.zero).domain :=
    mem_neumannSchrodingerOp_domain_of_Ioo (by norm_num : (0 : ℝ) < 1) (0 : ℝ → ℝ) MemLp.zero
      (by fun_prop) hdu (by fun_prop) (by simp [du]) (by simp [du])
      hddu (memLp_continuousOn_Ioo (by fun_prop)) hU_ae
  have hop := neumannSchrodingerOp_apply_ae_of_Ioo (by norm_num : (0 : ℝ) < 1) (0 : ℝ → ℝ)
    MemLp.zero (by fun_prop) hdu (by fun_prop) (by simp [du]) (by simp [du])
    hddu (memLp_continuousOn_Ioo (by fun_prop)) hU_ae hmem
  have hmem_lap : U ∈ (neumannLaplacian volume Ω).domain := by
    simpa [neumannSchrodingerOp_domain] using hmem
  have hlap : neumannLaplacian volume Ω ⟨U, hmem_lap⟩ =
      neumannSchrodingerOp volume Ω (0 : ℝ → ℝ) MemLp.zero ⟨U, hmem⟩ := by
    rw [neumannSchrodingerOp_apply_eq]
    simp [complexPotentialMulL2_zero]
  refine ⟨U, hU_ae, hmem_lap, ?_⟩
  rw [hlap]
  filter_upwards [hop] with t ht
  rw [ht]
  simp [ddu]

/-- Constant potential & source benchmark on `(0, 1)`: with `q ≡ 1`, `g ≡ 1`, and `λ = 1`,
`R_q(1) 1 =ᵐ 1 / 2` and `F(1) = 1 / 2`. -/
theorem const_sol_resolvent_Ioo_zero_one :
    let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let μ : Measure ℝ := volume
    ∃ (hq : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞ (μ.restrict (Ω : Set ℝ)))
      (g : Lp ℂ 2 (μ.restrict (Ω : Set ℝ))),
      (g =ᵐ[μ.restrict (Ω : Set ℝ)] fun _ ↦ (1 : ℂ)) ∧
      neumannSchrodingerResolvent μ Ω (fun _ : ℝ ↦ (1 : ℝ)) hq (1 : ℂ) g =ᵐ[
          μ.restrict (Ω : Set ℝ)]
        (fun _ ↦ (2⁻¹ : ℂ)) ∧
      sisoTransfer μ Ω (fun _ : ℝ ↦ (1 : ℝ)) hq g (1 : ℂ) = (2⁻¹ : ℂ) := by
  intro Ω μ
  let q : ℝ → ℝ := fun _ ↦ 1
  have hq : MemLp q ∞ (μ.restrict (Ω : Set ℝ)) :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by norm_num)
  let g_fn : ℝ → ℂ := fun _ ↦ 1
  let g : Lp ℂ 2 (μ.restrict (Ω : Set ℝ)) :=
    (memLp_continuousOn_Ioo (a := 0) (b := 1) continuousOn_const).toLp g_fn
  have hg_ae : g =ᵐ[μ.restrict (Ω : Set ℝ)] g_fn :=
    (memLp_continuousOn_Ioo (a := 0) (b := 1) continuousOn_const).coeFn_toLp
  have hlb : (neumannSchrodingerOp μ Ω q hq).HasLowerBound 1 :=
    neumannSchrodingerOp_hasLowerBound_of_ae μ Ω hq (ae_of_all _ fun _ ↦ le_rfl)
  have hres : -(1 : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet :=
    neg_mem_resolventSet_of_hasLowerBound μ Ω hq hlb (by norm_num)
  have hr : neumannSchrodingerResolvent μ Ω q hq (1 : ℂ) g =ᵐ[μ.restrict (Ω : Set ℝ)]
      (fun _ ↦ (2⁻¹ : ℂ)) := by
    refine neumannSchrodingerResolvent_eq_ae_of_Ioo (by norm_num : (0 : ℝ) < 1) q hq
      continuousOn_const (fun t _ ↦ hasDerivAt_const t (2⁻¹ : ℂ)) continuousOn_const rfl rfl
      (fun t _ ↦ hasDerivAt_const t (0 : ℂ))
      (memLp_continuousOn_Ioo (a := 0) (b := 1) continuousOn_const) hres
      (ae_of_all _ fun t ↦ by norm_num [q, g_fn]) hg_ae
  refine ⟨hq, g, hg_ae, hr, ?_⟩
  rw [sisoTransfer_def, complex_inner_L2_eq_Ioo zero_le_one]
  have hEq : ∫ t in (0 : ℝ)..1, conj (g t) *
      neumannSchrodingerResolvent μ Ω q hq (1 : ℂ) g t =
      ∫ _ in (0 : ℝ)..1, (2⁻¹ : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae, hr] with t hgt hrt
    rw [hgt, hrt]
    simp [g_fn]
  rw [hEq]
  simp

/-- Boundary sharpness negative witness on `(0, 1)`: the affine function `u(x) = x` satisfies
`-u'' = 0` classically in the interior `(0, 1)`, yet `u'(0) = 1 ≠ 0` and `u'(1) = 1 ≠ 0`, so its
`L²` class does not belong to `dom(neumannLaplacian)`. -/
theorem linear_notMem_neumannLaplacian_domain_Ioo_zero_one :
    let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    ∃ u : Lp ℂ 2 (volume.restrict Ω),
      (u =ᵐ[volume.restrict Ω] fun x : ℝ ↦ (x : ℂ)) ∧
      u ∉ (neumannLaplacian volume Ω).domain := by
  intro Ω
  let u_fn : ℝ → ℂ := fun x ↦ (x : ℂ)
  let u_lp : MemLp u_fn 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_continuousOn_Ioo (a := 0) (b := 1) (by fun_prop)
  let u : Lp ℂ 2 (volume.restrict Ω) := u_lp.toLp u_fn
  refine ⟨u, u_lp.coeFn_toLp, fun hmem ↦ ?_⟩
  rw [← neumannSchrodingerOp_zero] at hmem
  let U_re : TauCeti.W1p volume Ω 2 := TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)
  let x : ComplexW12 volume Ω := ComplexW12.ofPair U_re 0
  have hx : ComplexW12.toLp x = u := Lp.ext <| by
    filter_upwards [ComplexW12.toLp_apply_ae x,
      TauCeti.W1p.value_intervalCoord (a := 0) (b := 1) (p := 2), u_lp.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))]
      with t hxt hct hut hz
    have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) t = 0 := by
      have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      rw [hval0]; exact hz
    rw [hxt, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofPair,
      ComplexW12.im_ofPair, hct, h0, hut]
    simp [u_fn]
  have hre_grad : x.reGrad =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ ((1 : ℂ).re) := by
    rw [ComplexW12.reGrad_apply, ComplexW12.re_ofPair]
    simpa using TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have him_grad : x.imGrad =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ ((1 : ℂ).im) := by
    rw [ComplexW12.imGrad_apply, ComplexW12.im_ofPair, hg0]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t hz
    exact hz
  have ⟨ha, _⟩ := continuousOn_grad_endpoints_eq_zero_of_mem_neumannSchrodingerOp_domain
    (by norm_num : (0 : ℝ) < 1) (0 : ℝ → ℝ) MemLp.zero hmem hx
    (w := fun _ ↦ (1 : ℂ)) continuousOn_const hre_grad him_grad
  exact one_ne_zero ha

end Witnesses

end TauCeti.PDE
